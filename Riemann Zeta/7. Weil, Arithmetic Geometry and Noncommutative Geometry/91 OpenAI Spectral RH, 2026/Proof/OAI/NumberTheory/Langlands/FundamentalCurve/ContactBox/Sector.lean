-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Reel
public import OAI.NumberTheory.Langlands.FundamentalCurve.Arc.ArcSpot
import OAI.NumberTheory.Langlands.Ctx.Coherence
import OAI.NumberTheory.Langlands.PP.CutsBasic

/-!
# Arc sectors and static reels
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox


open scoped Ac NNReal
open _root_.MeasureTheory

variable {Ω : Type} [MeasurableSpace Ω]

/-- Data for sector with fields `tag`, `area`. See `FundamentalCurve.ContactBox.Shoot.fits`, `FundamentalCurve.ContactBox.Sector.date`. -/
structure Sector (μ : Measure Ω) where
  /-- Field of `Sector` with type `ℝ`. See `FundamentalCurve.ContactBox.Shoot.radical`, `FundamentalCurve.ContactBox.Shoot.wind_rk`. -/
  tag : ℝ
  /-- Field of `Sector` with type `Set Ω`. See `FundamentalCurve.ContactBox.Sector.finite`, `FundamentalCurve.ContactBox.Shoot.fits`. -/
  area : Set Ω
  meas : MeasurableSet area
  pos : 0 < μ.real area

variable {μ : Measure Ω}

namespace Sector

variable (e : Sector μ)

/-- In sector, `σ` denotes `μ.real e.area`. See `FundamentalCurve.ContactBox.Sector.width_eq`, `FundamentalCurve.ContactBox.Shoot.cutout_rank`. -/
def σ := μ.real e.area
/-- In sector, `rate` denotes `⟨e.tag,e.σ⟩`. See `FundamentalCurve.ContactBox.Drum.reel`. -/
abbrev rate : Cartridge := ⟨e.tag,e.σ⟩
/-- In sector, `width` denotes `(e.σ*d).toNNReal`. See `FundamentalCurve.ContactBox.Sector.date`, `FundamentalCurve.ContactBox.Sector.full`. -/
def width (d : ℝ) := (e.σ*d).toNNReal
/-- In sector, `span` denotes `Arc.spot e.area d`. See `FundamentalCurve.ContactBox.Sector.date`, `FundamentalCurve.ContactBox.Sector.full`. -/
abbrev span (d : ℝ) := Arc.spot e.area d

variable {d : ℝ}

lemma width_eq (hd : 0 ≤ d) : (e.width d : ℝ) = e.σ*d :=
  Real.coe_toNNReal _ (mul_nonneg e.pos.le hd)

lemma finite : μ e.area < ⊤ := by
  by_contra! h
  have := e.pos
  rw [Measure.real,top_le_iff.mp h, ENNReal.toReal_top] at this
  exact lt_irrefl _ this

lemma full (hd : 0 ≤ d) : ∫ ω, e.span d ω ∂μ = e.width d := by
  rw [Arc.integral_spot _ e.meas,e.width_eq hd]; rfl

lemma date (hd : 0 ≤ d) : Arc.EndDate μ (e.width d) (e.span d) :=
  Arc.spot_endDate e.meas e.finite hd (e.width_eq hd).ge

/-- In sector, `atTime` denotes `e.span (min (max t 0) d)`. See `FundamentalCurve.ContactBox.Sector.earlier`, `FundamentalCurve.ContactBox.Drum.Runs.on_dial`. -/
def atTime (d t : ℝ) := e.span (min (max t 0) d)

lemma earlier (hd : 0 ≤ d) (t) : Arc.Earlier (e.atTime d t) (e.span d) :=
  Arc.spot_earlier e.meas (le_min (le_max_right ..) hd) (min_le_right ..)

end Sector

variable {R : Ac.{0}} [Tensor R] {S : WireSys R} {T : ℝ → ℝ≥0 → R}

/-- In sector, `load` denotes `T c.tag c.width.toNNReal`. See `FundamentalCurve.ContactBox.Drum.place_iso`, `FundamentalCurve.ContactBox.Drum.placement`. -/
abbrev Cartridge.load (T : ℝ → ℝ≥0 → R) (c : Cartridge) : R := T c.tag c.width.toNNReal

/-- Common wire system, rail, and film data to make reels over all sectors. -/
structure Drum (S : WireSys R) (T : ℝ → ℝ≥0 → R)
    (K : Type) [TopologicalSpace K] [MeasurableSpace K] where
  /-- Field of `Drum` with type `S.Sub`. See `FundamentalCurve.ContactBox.Drum.reel`. -/
  clear : S.Sub
  /-- Field of `Drum` with type `Cartridge) (b : Bool) (a : ℝ) : S.pred (c.load T)`. See `FundamentalCurve.ContactBox.Drum.reel`. -/
  rail (c : Cartridge) (b : Bool) (a : ℝ) : S.pred (c.load T)
  /-- Field of `Drum` with type `Cartridge) (A : Light K) : S.pred (c.load T)`. See `FundamentalCurve.ContactBox.Drum.reel`. -/
  film (c : Cartridge) (A : Light K) : S.pred (c.load T)

namespace Drum

variable {K : Type} [TopologicalSpace K] [MeasurableSpace K] (m : Drum S T K)

/-- Construction for sector used in `FundamentalCurve.ContactBox.Drum.Runs.blend`, `FundamentalCurve.ContactBox.Drum.Runs.valid`. -/
def reel (j : ∀ k, Arc S (T k) Ω) (μ : Measure Ω) : Reel S K where
  Color := Sector μ
  σ := Sector.rate
  W c := c.load T
  clear := m.clear
  rail := m.rail
  film := m.film
  dial e d t := (j e.tag).kernel (e.width d) (e.atTime d t)
  wind e d := (j e.tag).wCut (e.width d) (e.span d)

/-- Conditions for sector with fields `mass`, `clear`. See `FundamentalCurve.ContactBox.Drum.Runs.valid`, `FundamentalCurve.ContactBox.Shoot.ready`. -/
structure Ready : Prop where
  mass {c : Cartridge} (h : 0 < c.width) : 0 < S.mass (c.load T)
  clear {c : Cartridge} (h : 0 < c.width) (b a) : m.clear.mem (m.rail c b a)
  rk_rail {c : Cartridge} (h : 0 < c.width) (b a) (ha : 0 ≤ a) (le : a ≤ c.width) :
    rk (rev (m.rail c b a)) = (c.width - a)/c.width
  compl {c : Cartridge} (h : 0 < c.width) (a b) (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a + b = c.width) :
    IsCompl (m.rail c false a) (m.rail c true b)

/-- Arc laws for the reading family. -/
structure Runs (μ : Measure Ω) (j : ∀ k, Arc S (T k) Ω) (p : Ω → ℝ → WinRead S) : Prop where
  good (ω d) : (p ω d).Good d
  shows (k) {w d} (h : Arc.EndDate μ w d) : (j k).Shows μ w d p
  kernel (k) {w d} (h : Arc.EndDate μ w d) : m.clear.mem ((j k).kernel w d)
  wind (k) {w d} (h : Arc.EndDate μ w d) {U} (x : S.pred U) : m.clear.mem ((j k).wCut w d x)
  cylinder (k) {w d} (h : Arc.EndDate μ w d) {U} {x : S.pred U} (hx : m.clear.mem x) :
    (j k).wCut w d x = S.ten.cyl _ x ⊔ (j k).den w d U

/-! ### Placement of wound cuts

Insertion in coefficient positions commutes with winding. -/
section

open Ctx

variable {j : ∀ k, Arc S (T k) Ω} {c : Cartridge} {d : Ω → ℝ}
    (a : (j c.tag).Packet μ c.width.toNNReal d)
    {X Y : Ctx Cartridge}
include a

local notation "L" => (Cartridge.load T)
local notation "embed" => put L S.ten
local notation "wind" => (Arc.wCut (j c.tag)) (Real.toNNReal c.width) d

lemma place_iso (i : X.Iso Y) (x) :
    embed (i.emb.pair (.refl (leaf c))) (wind x) = wind (embed i.emb x) := by
  change embed ((i.pair (.refl (leaf c))).emb) _ = _
  rw [put_iso,put_iso, Iso.coh_pair, Iso.coh_refl]
  apply eq_of_le_of_rk_ge
  · exact a.wCut_inc (i.coh L).hom le_rfl
  rw [rank_iso,a.rk_wCut,a.rk_wCut,rank_iso,a.rk_den,a.rk_den]
  have eq : S.mass (X.eval L) = S.mass (Y.eval L) := by
    have t : S.map (i.coh L).hom ⊤ = ⊤ :=
      (put_iso L S.ten i ⊤).symm.trans (map_top _)
    simpa only [t,S.rk_top] using (rank_iso S.toRankPP (i.coh L) ⊤).symm
  rw [eq]

lemma place_right (X Y : Ctx Cartridge) (x) :
    embed ((Emb.inr X Y).pair (.refl (leaf c))) (wind x) = wind (embed (.inr X Y) x) := by
  have e : ((Emb.inr X Y).pair (.refl (leaf c))).trans (Iso.assoc ..).emb = .inr .. :=
    Emb.ext (by rintro (_|_) <;> rfl)
  let i := Iso.assoc X Y (leaf c)
  have inj : Function.Injective (embed i.emb) := by
    intro u v h
    rw [put_iso,put_iso] at h
    exact (S.toPP.iso (i.coh L)).injective h
  apply inj
  unfold i
  rw [← put_trans, e, put_right, put_right, put_iso, Iso.coh_assoc]
  exact (a.wCut_lcyl ..).symm

lemma placement (e : X.Emb Y) (x) :
    embed (e.pair (.refl (leaf c))) (wind x) = wind (embed e x) := by
  obtain ⟨A,b,h⟩ := e.split
  let i := (Iso.braid A X).trans b
  have q : (Emb.inr A X).trans i.emb = e := Emb.ext h
  have f : ((Emb.inr A X).pair (.refl (leaf c))).trans (i.emb.pair (.refl _)) =
      e.pair (.refl _) := by
    rw [← q]
    exact Emb.ext (by rintro (_|_) <;> rfl)
  rw [← f,put_trans,place_right a,place_iso a,← put_trans,q]

end

variable {m} {j : ∀ k, Arc S (T k) Ω} {p : Ω → ℝ → WinRead S}

lemma Runs.valid (r : m.Runs μ j p) (h : m.Ready) :
    (m.reel j μ).Valid where
  pos e := e.pos
  mass := h.mass
  dial e _ hd t := r.kernel e.tag ((e.date hd.le).earlier (e.earlier hd.le t))
  rail := h.clear
  wind e _ hd _ x := r.wind e.tag (e.date hd.le) x
  cylinder e _ hd _ _ hx := by
    have eq := r.cylinder e.tag (e.date hd.le) hx
    rw [(r.shows e.tag (e.date hd.le)).den_bot (e.full hd.le), sup_bot_eq] at eq
    exact eq
  place e d hd _ _ _ _ := placement (j := j) (c := e.rate.slot d) (r.shows e.tag (e.date hd.le)).toPacket _ _
  rk_rail := h.rk_rail
  compl_rail := h.compl

end Drum

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
