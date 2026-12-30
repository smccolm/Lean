-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Sheaves.Defs
import GaussianModel.Foundations.Sites.SortedChain
import GaussianModel.Foundations.Sites.Binomial

noncomputable section
namespace GaussianFoundations
open Lin.Sub Sheaf MeasureTheory Set
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] {ι : Type} [Finite ι]

namespace Places

/-- `Nat.card ι - rk (sat F)`, as used in `Places.sheafCorank_top`, `Places.sheafCorank_move`. -/
def sheafCorank (F : L.Sheaf ι) : ℝ := Nat.card ι - rk (sat F)

/-- Construction for places used in `Places.words_nil`, `Places.words_rel`. -/
def words (I : ℕ → L.Sheaf Unit) : ℕ → ℕ → L.Sheaf Unit
  | _, 0 => ⊤
  | 0, _ + 1 => ⊥
  | m + 1, k + 1 => words I m (k + 1) ⊔ words I m k * I m

/-- Construction for places used in `Places.wordOrder_le`, `Places.wordOrder_zero`. -/
def wordOrder {m : ℕ} (k : ℕ) (e : Fin m → ℝ≥0∞) : ℝ≥0∞ := (Finset.univ.powersetCard k).inf fun t => ∑ i ∈ t, e i

/-- Predicate for places used in `Places.sat_words`, `Places.image_words`. -/
def Separate (I : ℕ → L.Sheaf Unit) (m : ℕ) : Prop :=
  ∃ S : ℕ → Set Site, (∀ i < m, Lies (S i) (I i)) ∧ ∀ j < m, ∀ i < j, Disjoint (S i) (S j)

/-- Structure for places with fields including `Place`, `semifinite`, `exists_continuous`, `law`. See `Places.lenTo_eq`. -/
class Orders (L : Lin) [World L] [Sheaves L] where
  /-- Field of `Orders` used by `Heights.real_upTo`, `Places.ofReal_lenTo`. -/
  Place : Type
  /-- Field of `Orders` with values in `TopologicalSpace Place]`. -/
  [topology : TopologicalSpace Place]
  /-- Field of `Orders` with values in `MeasureSpace Place]`. -/
  [measure : MeasureSpace Place]
  [opensMeasurable : OpensMeasurableSpace Place]
  [openPos : (volume : Measure Place).IsOpenPosMeasure]
  semifinite {s : Set Place} : MeasurableSet s → volume s ≠ 0 → ∃ t ⊆ s, MeasurableSet t ∧ volume t ≠ 0 ∧ volume t ≠ ∞
  exists_continuous {f : Place → ℝ≥0∞} : Measurable f → ∃ g, Continuous g ∧ ∀ᵐ v, f v = g v
  law {ι : Type} [Finite ι] (F : L.Sheaf ι) (v : Place) : Measure ℝ≥0∞
  law_univ {ι : Type} [Finite ι] (F : L.Sheaf ι) (v) : law F v univ = Nat.card ι

export Orders (law law_univ semifinite)
/-- Order distribution of a sheaf at a place, exported from `Orders.law`. -/
add_decl_doc law
attribute [simp] law_univ

/-- `Orders.Place L`, as used in `Places.val_perm`, `Places.image_map`. -/
abbrev _root_.GaussianFoundations.Lin.Place (L : Lin) [World L] [Sheaves L] [Orders L] : Type := Orders.Place L

section
variable [Orders L]

instance : TopologicalSpace L.Place := Orders.topology
instance : MeasureSpace L.Place := Orders.measure
instance : OpensMeasurableSpace L.Place := Orders.opensMeasurable
instance : (volume : Measure L.Place).IsOpenPosMeasure := Orders.openPos
instance (F : L.Sheaf ι) (v : L.Place) : IsFiniteMeasure (law F v) := ⟨by simp⟩
instance (I : L.Sheaf Unit) (v : L.Place) : IsProbabilityMeasure (law I v) := ⟨by simp⟩

/-- `(law F v).real (Ioi (ENNReal.ofReal a))`, as used in `Places.ae_tail_zero`, `Places.tail_top`. -/
def tail (F : L.Sheaf ι) (v : L.Place) (a : ℝ) : ℝ := (law F v).real (Ioi (ENNReal.ofReal a))

/-- `sInf {a | 0 ≤ a ∧ tail F v a ≤ t}`, as used in `Places.quantile_le`, `Places.quantile_move`. -/
def quantile (F : L.Sheaf ι) (t : ℝ) (v : L.Place) : ℝ := sInf {a | 0 ≤ a ∧ tail F v a ≤ t}

/-- `∫ b in Ioc 0 a, (Nat.card ι - tail F v b)`, as used in `Places.lenTo_eq`, `Places.le_lenTo`. -/
def lenTo (F : L.Sheaf ι) (v : L.Place) (a : ℝ) : ℝ := ∫ b in Ioc 0 a, (Nat.card ι - tail F v b)

/-- `∫ v, lenTo F v (J v)`, as used in `Places.lenMod_bot`, `Places.lenMod_top`. -/
def lenMod (J : L.Place → ℝ) (F : L.Sheaf ι) : ℝ := ∫ v, lenTo F v (J v)

/-- `∫ a in Ioi 0, (tail F v a - sheafCorank F)`, as used in `Places.locLen_move`, `Places.locLen_sheaf`. -/
def locLen (F : L.Sheaf ι) (v : L.Place) : ℝ := ∫ a in Ioi 0, (tail F v a - sheafCorank F)

/-- `height F - ∫ v, locLen F v`, as used in `Places.hiddenPart_sup`, `Places.hiddenDegree_mul`. -/
def hid (F : L.Sheaf ι) : ℝ := height F - ∫ v, locLen F v

end

/-- Structure for places with fields including `law_move`, `continuous_law`, `measurable_tail`, `corank_le_tail`. See `Places.pure_iff`. -/
class Smith (L : Lin) [World L] [Sheaves L] extends Orders L where
  law_move {ι : Type} [Finite ι] (g) (F : L.Sheaf ι) (v : L.Place) : law (move g F) v = law F v
  continuous_law {ι : Type} [Finite ι] (F : L.Sheaf ι) {g : ℝ≥0∞ → ℝ} : Continuous g → Continuous fun v : L.Place => ∫ e, g e ∂law F v
  measurable_tail {ι : Type} [Finite ι] (F : L.Sheaf ι) : Measurable fun p : L.Place × ℝ => tail F p.1 p.2
  corank_le_tail {ι : Type} [Finite ι] (F : L.Sheaf ι) (v a) : sheafCorank F ≤ tail F v a
  tail_sheaf {ι : Type} [Finite ι] (X : L.Sub ι) (v a) : tail (sheaf X) v a = sheafCorank (sheaf X)
  tail_anti {ι : Type} [Finite ι] {F G : L.Sheaf ι} (h : F ≤ G) (v a) : tail G v a ≤ tail F v a
  tail_prod {ι κ : Type} [Finite ι] [Finite κ] (F : L.Sheaf ι) (G : L.Sheaf κ) (v a) : tail (F.prod G) v a = tail F v a + tail G v a
  tail_le_of_injective {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {F : L.Sheaf ι} {G : L.Sheaf κ}
    (h : sheaf (sat F) ⊓ G.comap f = F) (v a) : tail F v a - sheafCorank F ≤ tail G v a - sheafCorank G
  tail_le_of_surjective {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {F : L.Sheaf ι} {G : L.Sheaf κ} (h : F.map f ≤ G)
    (h' : sheaf (sat G) ≤ (sheaf (sat F)).map f ⊔ G) (v a) : tail G v a - sheafCorank G ≤ tail F v a - sheafCorank F
  tail_map_le {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X Y : L.Sub ι} (hX : Bdl X) (hY : Bdl Y) (v a) :
    tail ((sheaf X).map f) v a ≤ tail ((sheaf Y).map f) v a + exc Y X
  lenTo_map_le {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {F G : L.Sheaf ι} (h : F ≤ G) (v a) :
    lenTo (G.map f) v a - lenTo (F.map f) v a ≤ lenTo G v a - lenTo F v a
  ae_integrableOn_tail {ι : Type} [Finite ι] (F : L.Sheaf ι) : ∀ᵐ v : L.Place, IntegrableOn (fun a => tail F v a - sheafCorank F) (Ioi 0)
  integrable_locLen {ι : Type} [Finite ι] (F : L.Sheaf ι) : Integrable (locLen F)
  hiddenLength_anti {ι : Type} [Finite ι] {F G : L.Sheaf ι} : F ≤ G → sat G ≤ sat F → hid G ≤ hid F
  locLen_exact {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {F G : L.Sheaf ι} : F ≤ G → sat G ≤ sat F → ∀ᵐ v : L.Place,
    locLen F v - locLen G v = (locLen (F ⊓ ker f) v - locLen (G ⊓ ker f) v) + (locLen (F.map f) v - locLen (G.map f) v)

export Smith (law_move continuous_law measurable_tail corank_le_tail tail_sheaf tail_anti tail_prod tail_le_of_injective
  tail_le_of_surjective tail_map_le lenTo_map_le ae_integrableOn_tail integrable_locLen hiddenLength_anti locLen_exact)
attribute [simp] law_move

/-- Structure for places with fields including `lin`, `val`, `image`, `val_perm`. See `Places.Thin.exists_fibre`. -/
structure Fibre (L : Lin) [World L] [Sheaves L] where
  /-- Field of `Fibre` used by `Places.Thin.exists_fibre`, `Places.Proof.exists_fibre`. -/
  lin : Lin
  /-- Field of `Fibre` used by `Places.Thin.exists_fibre`, `Places.Proof.exists_fibre`. -/
  [tensor : Tensor lin]
  /-- Field of `Fibre` used by `Places.val`. -/
  val : Spec L lin
  /-- Field of `Fibre` used by `Places.Thin.exists_fibre`, `Places.Proof.exists_fibre`. -/
  image : Lax (Core.lin L) lin
  val_perm {ι : Type} [Finite ι] (g) (X : L.Sub ι) : val (perm g X) = perm g (val X)
  image_move {ι : Type} [Finite ι] (g) (F : L.Sheaf ι) : image (move g F) = perm g (image F)
  image_sheaf {ι : Type} [Finite ι] {X : L.Sub ι} : Bdl X → image (sheaf X) = val X
  image_map {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (F : L.Sheaf ι) : image (F.map f) = (image F).map f
  image_product {ι κ : Type} [Finite ι] [Finite κ] {F : L.Sheaf ι} {G : L.Sheaf κ} : Sheaf.Apart F G → image (F ⊠ G) = (image F).tens (image G)

end Places
open Places

/-- Structure for places with fields including `law_product`, `tail_left_sup_right`, `tail_sup_inf`, `tail_sorted`. See `Places.val_perm`. -/
class Places (L : Lin) [World L] [Sheaves L] extends Smith L where
  law_product {ι κ : Type} [Finite ι] [Finite κ] {F : L.Sheaf ι} {G : L.Sheaf κ} (h : Sheaf.Apart F G) (v : L.Place) :
    law (F ⊠ G) v = law F v ∗ law G v
  tail_left_sup_right {ι κ : Type} [Finite ι] [Finite κ] {F : L.Sheaf ι} {G : L.Sheaf κ} (h : Sheaf.Apart F G) (v a) :
    tail (F.left κ ⊔ G.right ι) v a = tail F v a * tail G v a
  tail_sup_inf {ι : Type} [Finite ι] {S} {I : L.Sheaf Unit} {F G : L.Sheaf ι} (hI : Lies S I) (hF : Lies Sᶜ F) (hG : Lies Sᶜ G)
    (h : F ≤ G) (v a) : tail (F ⊔ G ⊓ I.pow ι) v a = tail G v a + (tail F v a - tail G v a) * tail I v a
  tail_sorted {I : ℕ → L.Sheaf Unit} {m : ℕ} (h : Separate I m) {v a s} (hs : ∀ i < m, tail (I i) v a = s) (k) :
    tail (sorted I m k) v a = 1 - binTail (1 - s) m k
  law_words {I : ℕ → L.Sheaf Unit} {m : ℕ} (h : Separate I m) (k) (v : L.Place) :
    law (words I m k) v = (Measure.pi fun i : Fin m => law (I i) v).map (wordOrder k)
  hiddenLength_sup_pow {ι : Type} [Finite ι] {I : L.Sheaf Unit} {F : L.Sheaf ι} : Sheaf.Apart I F → hid (F ⊔ I.pow ι) = sheafCorank I * hid F + sheafCorank F * hid I
  hiddenLength_sorted_le {I : ℕ → L.Sheaf Unit} {m : ℕ} (h : Separate I m) {r d} (hr : ∀ i < m, rk (sat (I i)) = r) (hd : ∀ i < m, hid (I i) = d) (k) :
    hid (sorted I m k) ≤ m * (1 - binTail r (m - 1) k) * d
  hiddenLength_words {I : ℕ → L.Sheaf Unit} {m : ℕ} (h : Separate I m) (k) : hid (words I m k) = hid (sorted I m k)
  /-- Field of `Places` used by `Places.mul_distAt_eq`, `Places.tendsto_distAt`. -/
  order : L.Div → L.Place → ℝ
  order_nonneg (V v) : 0 ≤ order V v
  measurable_order (V) : Measurable (order V)
  integrable_order (V) : Integrable (order V)
  integral_order {V : L.Div} : 0 ≤ V → ∫ v, order V v = ddeg V
  order_add {V V' : L.Div} : 0 ≤ V → 0 ≤ V' → ∀ᵐ v : L.Place, order (V + V') v = order V v + order V' v
  order_inf {V V' : L.Div} : 0 ≤ V → 0 ≤ V' → ∀ᵐ v : L.Place, order (V ⊓ V') v = min (order V v) (order V' v)
  order_smul {V : L.Div} {c : ℝ} : 0 ≤ V → 0 ≤ c → ∀ᵐ v : L.Place, order (c • V) v = c * order V v
  law_ideal {V : L.Div} : 0 ≤ V → ∀ᵐ v : L.Place, law (ideal V) v = .dirac (ENNReal.ofReal (order V v))
  lenMod_order {ι : Type} [Finite ι] {V : L.Div} (h : 0 ≤ V) (F : L.Sheaf ι) : lenMod (order V) F = len F ((ideal V).pow ι)
  /-- Field of `Places` used by `Places.Fib`, `Places.val`. -/
  fibre : L.Place → Fibre L
  continuous_rk_image {ι : Type} [Finite ι] (F : L.Sheaf ι) : Continuous fun v : L.Place => letI := (fibre v).tensor; rk ((fibre v).image F)
  ae_rk_image {ι : Type} [Finite ι] (F : L.Sheaf ι) : ∀ᵐ v : L.Place, letI := (fibre v).tensor; rk ((fibre v).image F) = Nat.card ι - tail F v 0
  tail_inf_comap {ι : Type} [Finite ι] (f : Mat ι Unit) {Y : L.Sub ι} {I : L.Sheaf Unit} : Bdl Y → Sheaf.Apart I (sheaf Y) → ∀ᵐ v : L.Place,
    tail (sheaf Y ⊓ I.comap f) v 0 = Nat.card ι - rk Y + ((law ((sheaf Y).map f) v).prod (law I v)).real {e | e.1 < e.2}

namespace Places
variable [Places L] {κ : Type} [Finite κ] (v : L.Place)

/-- `(fibre v).lin`, as used in `Places.val_perm`, `Places.image_map`. -/
def Fib : Lin := (fibre v).lin

instance : Tensor (Fib v) := (fibre v).tensor

/-- `(fibre v).val`, as used in `Places.val_perm`, `Places.image_sheaf`. -/
def val : Spec L (Fib v) := (fibre v).val

/-- `(fibre v).image`, as used in `Places.image_map`, `Places.image_move`. -/
def image : Lax (Core.lin L) (Fib v) := (fibre v).image

/-- `Nat.card ι - rk (image v F)`, as used in `Places.continuous_share`, `Places.ae_tail_zero`. -/
def share (F : L.Sheaf ι) (v : L.Place) : ℝ := Nat.card ι - rk (image v F)

theorem val_perm (g) (X : L.Sub ι) : val v (perm g X) = perm g (val v X) := (fibre v).val_perm g X
theorem image_move (g) (F : L.Sheaf ι) : image v (move g F) = perm g (image v F) := (fibre v).image_move g F
@[simp] theorem image_sheaf {X : L.Sub ι} (h : Bdl X) : image v (sheaf X) = val v X := (fibre v).image_sheaf h
@[simp] theorem image_map (f : Mat ι κ) (F : L.Sheaf ι) : image v (F.map f) = (image v F).map f := (fibre v).image_map f F
theorem image_product {F : L.Sheaf ι} {G : L.Sheaf κ} (h : Sheaf.Apart F G) : image v (F ⊠ G) = (image v F).tens (image v G) :=
  (fibre v).image_product h

@[fun_prop] theorem continuous_share (F : L.Sheaf ι) : Continuous (share F) := continuous_const.sub (continuous_rk_image F)

theorem ae_tail_zero (F : L.Sheaf ι) : ∀ᵐ v : L.Place, tail F v 0 = share F v :=
  (ae_rk_image F).mono fun v (h : rk (image v F) = _) => by rw [share, h]; ring

end Places
end GaussianFoundations
