-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Categories.StrictConstants.Realisation
import GaussianModel.Foundations.Categories.FirstLimit.Distance
import GaussianModel.Foundations.RiemannRoch.Basic

noncomputable section
namespace GaussianFoundations.Cat.Frames
open CategoryTheory MonoidalCategory Statement Bridge Lin.Sub
open GaussianFoundations.Sheaf (sat sheaf H0 H1)
variable {D : Type} [SmallCategory D] [Abelian D] [MonoidalCategory D] [SymmetricCategory D] [Numbers D] [Statement.Rules D] {E E' W W' : D}
  {L : Lin} [World L] {κ ν : Type} [Finite κ] [Finite ν] {c : Chart L W} {F F' X Y Y' : SumSubobject W κ}

omit [MonoidalCategory D] [SymmetricCategory D] [Rules D] in
theorem chart_ext {c c' : Chart L W} (h : ∀ {κ : Type} [Finite κ] (X : SumSubobject W κ), c X = c' X) : c = c' := by
  obtain ⟨⟨⟨⟩⟩⟩ := c; obtain ⟨⟨⟨⟩⟩⟩ := c'; congr; funext _ _ X; exact h X

omit [MonoidalCategory D] [SymmetricCategory D] [Rules D] in
theorem chart_inf_ker (f : Mat κ ν) : c (X ⊓ ker f) = c X ⊓ ker f := by simp

/-- Conditions for charts with fields `bdl`, `ht_eq`, `h0_eq`. See `Cat.Frames.Match.le`. -/
structure Keeps (c : Chart L W) : Prop where
  bdl {κ : Type} [Finite κ] (X : SumSubobject W κ) : Bdl (c X)
  ht_eq {κ : Type} [Finite κ] {X : SumSubobject W κ} : Sat X ⊤ → ht (c X) = -dgr X
  h0_eq {κ : Type} [Finite κ] {X' X : SumSubobject W κ} {E : D} : Sat X' ⊤ → Sat X ⊤ → IsQuot X' X E → ∀ w, h0 (c X') (c X) w = h₀ E w

theorem bundle_quot (s : Sat Y' ⊤) (q : IsQuot Y' Y E) : IsBundle E := q.bundle_iff.2 (s.mono q.le le_top)
omit [MonoidalCategory D] [SymmetricCategory D] [Rules D] in
theorem sat_self (X : SumSubobject W κ) : Sat X X := ⟨le_rfl, fun _ l k _ => l.antisymm k ▸ le_rfl⟩
theorem sat_push (s : Sat X ⊤) (u : W ⟶ W') [IsIso u] : Sat (push u X) ⊤ := by simpa using s.push u

namespace Keeps
variable (h : Keeps c)
include h

omit [MonoidalCategory D] [SymmetricCategory D] [Rules D] in
theorem isSubbundlePair_of_le (l : Y' ≤ Y) : IsSubbundlePair (c Y') (c Y) := ⟨h.bdl _, h.bdl _, c.mono l⟩

theorem pull (u : W' ⟶ W) [IsIso u] : Keeps (c.pull u) :=
  ⟨fun _ => h.bdl _, fun s => by simpa using h.ht_eq (sat_push s u), fun s t q => h.h0_eq (sat_push s u) (sat_push t u) (q.push u)⟩

theorem neutral (d : dgr X = 0) : Neutral (c X) := ⟨h.bdl X, by simp [h.ht_eq (sat_top_of_dgr_eq_zero c.spec.const d), d]⟩

theorem slopes_eq (s : Sat Y' ⊤) (t : Sat Y ⊤) (q : IsQuot Y' Y E) : GaussianFoundations.slopes (c Y') (c Y) = Statement.slopes E :=
  have := slopes_finite (bundle_quot s q)
  GaussianFoundations.slopes_eq (h.isSubbundlePair_of_le q.le) (Rules.slopes_moment (bundle_quot s q)).1 (h.h0_eq s t q)

theorem step_eq {a} (s' : Sat Y' ⊤) (t : Sat X ⊤) (s : Sat Y ⊤) (q : IsQuot Y' X E) (q' : IsQuot X Y E') (ge : ∀ᵐ x ∂Statement.slopes E, a ≤ x)
    (lt : ∀ᵐ x ∂Statement.slopes E', x < a) : step (c Y') (c Y) a = c X := by
  have k := h.isSubbundlePair_of_le (q.le.trans q'.le)
  rw [← h.slopes_eq s' t q, ← slopesGe_iff_ae (h.isSubbundlePair_of_le q.le)] at ge
  have e := slopes_Ici (h.isSubbundlePair_of_le q'.le) a
  rw [h.slopes_eq t s q', MeasureTheory.Measure.real, show Statement.slopes E' (.Ici a) = 0 from by simpa [MeasureTheory.ae_iff, Set.Ici] using lt] at e
  exact (eq_of_le_of_rk_le (ge.le_step k (h.isSubbundlePair_of_le q.le) (le_step k a) (c.mono q'.le))
    ((rk_mono (step_mono k (h.isSubbundlePair_of_le q'.le) (c.mono q.le) le_rfl a)).trans (sub_eq_zero.1 e.symm).le)).symm

end Keeps

variable [Sheaves L] {G G' : L.Sheaf κ}

/-- Match in the construction of charts. See `Cat.Frames.Match.le`. -/
inductive Match (c : Chart L W) : SumSubobject W κ → L.Sheaf κ → Prop
  | mk {ν : Type} [Finite ν] {Y : SumSubobject W ν} (f : Mat ν κ) : Sat Y ⊤ → Match c (Y.map f) ((sheaf (c Y)).map f)

theorem map_fibre {L : Lin} {α β : Type} [Finite α] [Finite β] (X : L.Sub α) (Y : L.Sub β) (f f') (g : Mat κ ν) :
    (X.prod Y ⊓ ker (f'.comp .snd - (g.comp f).comp .fst)).map (f.comp .fst) = X.map f ⊓ (Y.map f').comap g := by
  ext x; simp only [mem_map, Lin.Sub.mem_inf, mem_prod, mem_comap, Lin.Sub.mem_bot, Mat.sub_app, Mat.comp_app, Mat.pull_app, sub_eq_zero]
  exact ⟨fun ⟨z, h, e⟩ => ⟨⟨_, h.1.1, e⟩, _, h.1.2, e ▸ h.2⟩, fun ⟨⟨y, h, e⟩, z, h', e'⟩ => ⟨Sum.elim y z, by simp [*]⟩⟩

namespace Match

omit [MonoidalCategory D] [SymmetricCategory D] [Rules D] in
theorem of_sat (s : Sat X ⊤) : Match c X (sheaf (c X)) := by simpa using mk (c := c) (1 : Mat κ κ) s
omit [MonoidalCategory D] [SymmetricCategory D] [Rules D] in
theorem map (m : Match c F G) (f : Mat κ ν) : Match c (F.map f) (G.map f) := by obtain ⟨g, s⟩ := m; simp only [Lin.Sub.map_map]; exact mk _ s

variable (h : Keeps c) (m : Match c F G)
include h m

theorem fibre {F' G'} (m' : Match c F' G') (g : Mat κ ν) : Match c (F ⊓ F'.comap g) (G ⊓ G'.comap g) := by
  obtain ⟨f, s⟩ := m; obtain ⟨f', s'⟩ := m'
  rw [← map_fibre, ← map_fibre, ← Sheaf.sheaf_prod (h.bdl _) (h.bdl _), ← Sheaf.sheaf_ker, ← c.map_prod, ← Sheaf.sheaf_inf (h.bdl _) (by in_class),
    ← chart_inf_ker]
  exact mk _ (c.sat_inf_ker ((s.comap_top _).inf_top (s'.comap_top _)) _)

theorem inf (m' : Match c F' G') : Match c (F ⊓ F') (G ⊓ G') := by simpa using m.fibre h m' 1
theorem comap (f : Mat ν κ) : Match c (F.comap f) (G.comap f) := by simpa using (of_sat (sat_self ⊤)).fibre h m f
theorem inf_ker (f : Mat κ ν) : Match c (F ⊓ ker f) (G ⊓ ker f) := by simpa using m.fibre h (of_sat (sat_bot c.spec.bundle ⊤)) f
omit [MonoidalCategory D] [SymmetricCategory D] [Rules D] in
theorem sat_eq : sat G = c F := by obtain ⟨f, s⟩ := m; simp [h.bdl]

theorem height_eq : Sheaf.height G = -dgr F := by
  obtain @⟨_, _, Y, f, s⟩ := m
  rw [Sheaf.height_map_sheaf _ (h.bdl _), ← chart_inf_ker, h.ht_eq (c.sat_inf_ker s f), h.ht_eq s, ← size_exact degree f Y]; ring

theorem le (m' : Match c F' G') (l : F ≤ F') : G ≤ G' :=
  have k := inf_eq_left.2 l ▸ m.inf h m'
  inf_eq_left.1 (Sheaf.eq_of_le inf_le_left (by rw [m.sat_eq h, k.sat_eq h]) (by rw [m.height_eq h, k.height_eq h]))

theorem unique (m' : Match c F G') : G = G' := (m.le h m' le_rfl).antisymm (m'.le h m le_rfl)

theorem H0_eq (q : IsQuot ⊥ F E) (w) : H0 ⊥ G w = h₀ E w := by
  obtain @⟨_, _, Y, f, s⟩ := m
  rw [Sheaf.H0_map_sheaf f (h.bdl _), ← chart_inf_ker]
  refine h.h0_eq (c.sat_inf_ker s f) s ⟨inf_le_left, ?_⟩ w
  obtain ⟨A, g, i, rfl⟩ := exists_im Y
  obtain ⟨B, g', p, i', e, _, z⟩ := q.out
  obtain ⟨u, _, e⟩ := exists_epi ⟨i', e.trans (map_im ..)⟩
  exact ⟨A, g, u ≫ p, i, rfl, inferInstance, fun a => by simp [z, ← ev_app, funext e]⟩

theorem H1_eq (q : IsQuot ⊥ F E) (w) : H1 ⊥ G w = h₁ E w := by
  simp [H1, h₁_eq (bundle_quot (sat_bot c.spec.bundle _) q), m.H0_eq h q, m.sat_eq h, m.height_eq h, q.size rank, q.size degree]; ring

end Match

variable {C : Constants L} {I : Type} {A : I → L.Sub Unit} (σ : Sections C A)

/-- `∃ G, Match c F G ∧ σ.Dom G ∧ ∀ k, c (Y k) = σ.Γ k G`, as used in `Cat.Frames.Reads.inf`, `Cat.Frames.Reads.map`. -/
def Reads (c : Chart L W) (F : SumSubobject W κ) (Y : ∀ k, SumSubobject W (Fin k × κ)) : Prop := ∃ G, Match c F G ∧ σ.Dom G ∧ ∀ k, c (Y k) = σ.Γ k G

/-- In the treatment of charts, `Holds` denotes `σ.Dom ((sheaf X).map f) ∧ ∀ k, Y k = σ.Γ k ((sheaf X).map f)`. -/
def Holds (X : L.Sub ν) (f : Mat ν κ) (Y : ∀ k, L.Sub (Fin k × κ)) : Prop := σ.Dom ((sheaf X).map f) ∧ ∀ k, Y k = σ.Γ k ((sheaf X).map f)

/-- Conditions for charts with fields `regular`, `holds`. See `Cat.Frames.Carries.trans`. -/
structure Carries (c c' : Chart L W) : Prop where
  regular {κ : Type} [Finite κ] {X : SumSubobject W κ} : C.regular A (c X) → C.regular A (c' X)
  holds {κ ν : Type} [Finite κ] [Finite ν] {X : SumSubobject W ν} {f : Mat ν κ} {Y : ∀ k, SumSubobject W (Fin k × κ)} : Sat X ⊤ →
    Holds σ (c X) f (fun k => c (Y k)) → Holds σ (c' X) f fun k => c' (Y k)

variable {σ} {Y Y' : ∀ k, SumSubobject W (Fin k × κ)}

omit [MonoidalCategory D] [SymmetricCategory D] [Rules D] in
theorem Carries.trans {c' c'' : Chart L W} (h : Carries σ c c') (k : Carries σ c' c'') : Carries σ c c'' :=
  ⟨fun r => k.regular (h.regular r), fun s r => k.holds s (h.holds s r)⟩

omit [MonoidalCategory D] [SymmetricCategory D] [Rules D] in
theorem Carries.reads {c' : Chart L W} (h : Carries σ c c') : Reads σ c F Y → Reads σ c' F Y := by
  rintro ⟨_, ⟨f, s⟩, r⟩; exact ⟨_, .mk f s, h.holds s r⟩

omit [MonoidalCategory D] [SymmetricCategory D] [Rules D] in
theorem Reads.const (s : Sat X ⊤) (k : C (c X)) (o : On σ.sitesᶜ (c X)) : Reads σ c X fun _ => X.right _ :=
  ⟨_, .of_sat s, σ.dom_const k o, by simp [σ.Γ_const _ k o]⟩

variable (h : Keeps c)
include h

theorem Reads.inf : Reads σ c F Y → Reads σ c F' Y' → Reads σ c (F ⊓ F') fun k => Y k ⊓ Y' k := fun ⟨_, m, d, e⟩ ⟨_, m', d', e'⟩ =>
  ⟨_, m.inf h m', σ.Dom.inf d d', by simp [e, e', σ.Γ_inf _ d d']⟩

theorem Reads.comap (f : Mat ν κ) : Reads σ c F Y → Reads σ c (F.comap f) fun k => (Y k).comap (f.right _) := fun ⟨_, m, d, e⟩ =>
  ⟨_, m.comap h f, σ.Dom.comap d, by simp [e, σ.Γ_comap _ f d]⟩

theorem Reads.map (f : Mat κ ν) (i : F ⊓ ker f = ⊥) : Reads σ c F Y → Reads σ c (F.map f) fun k => (Y k).map (f.right _) := fun ⟨_, m, d, e⟩ =>
  ⟨_, m.map f, σ.Dom.map d, by simp [e, σ.Γ_map_of_injective f d (by rw [← Sheaf.sat_eq_bot, (m.inf_ker h f).sat_eq h, i, c.map_bot])]⟩

theorem Keeps.carries (θ : W ⟶ W) [IsIso θ] {Φ : SumSubobject W Bool} (e : Φ = im fun b => bif b then θ else 𝟙 W) (k : C (c Φ)) (o : On σ.sitesᶜ (c Φ)) :
    Carries σ c (c.pull θ) := by
  let Ψ (κ : Type) [Finite κ] : SumSubobject W (κ ⊕ κ) := inter fun i : κ => Φ.comap (.pull fun b => bif b then .inr i else .inl i)
  have mem {κ : Type} [Finite κ] x : x ∈ Ψ κ ↔ ∀ i, el θ (x (.inl i)) = x (.inr i) := by simp [Ψ, e, mem_im, funext_iff]
  have k (κ : Type) [Finite κ] : C (c (Ψ κ)) ∧ On σ.sitesᶜ (c (Ψ κ)) := by simp only [Ψ, c.map_inter, c.map_comap]; constructor <;> in_class
  have s (κ : Type) [Finite κ] : Sat (Ψ κ) ⊤ := sat_top_of_dgr_eq_zero c.spec.const <|
    (flat c.spec.const).inter fun _ => (flat c.spec.const).comap (e ▸ dgr_im_eq_zero c.spec.const c.spec.const _)
  have eq {κ : Type} [Finite κ] (X : SumSubobject W κ) : (X.comap .fst ⊓ Ψ κ).map .snd = push θ X := by
    ext y; simp only [mem_map, Lin.Sub.mem_inf, mem_comap, mem, mem_push, Mat.pull_app]
    exact ⟨fun ⟨x, h, e⟩ => ⟨_, h.1, e ▸ funext h.2⟩, fun ⟨x, h, e⟩ => ⟨Sum.elim x y, ⟨h, congrFun e⟩, rfl⟩⟩
  refine ⟨fun r => ?_, fun {κ _ _ _ X f Y} t r => ?_⟩
  · rw [Chart.pull_apply, ← eq, c.map_map, c.map_inf, c.map_comap]; exact Class.map _ (Class.inf _ (Class.comap _ r) (C.regular_const (k _).1))
  obtain ⟨G, m, d, e⟩ := ((Reads.comap h .fst ⟨_, .mk f t, r⟩).inf h (.const (s κ) (k κ).1 (k κ).2)).map h .snd <| le_bot_iff.1 fun x l => by
    have z i : x (.inr i) = 0 := by simpa using congrFun (Lin.Sub.mem_bot.1 l.2) i
    simpa [funext_iff, z] using (mem x).1 l.1.2
  rw [eq, ← pushHom_apply, Hom.map_map] at m
  obtain rfl := m.unique h (.mk f (sat_push t θ))
  refine ⟨d, fun j => .trans (congrArg (c ·) ?_) (e j)⟩
  ext y; simp only [mem_map, Lin.Sub.mem_inf, mem_comap, mem_right, mem, pushHom_apply, mem_push, Mat.pull_app, Mat.right_app]
  exact ⟨fun ⟨x, h, e⟩ => ⟨fun p => Sum.elim (x ⟨p.1, ·⟩) (y ⟨p.1, ·⟩) p.2, ⟨h, fun _ _ => congrFun e _⟩, rfl⟩,
    fun ⟨x, h, e⟩ => ⟨_, h.1, e ▸ funext fun _ => h.2 ..⟩⟩

end GaussianFoundations.Cat.Frames
