-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Sheaves.Construction.EulerDegree

noncomputable section
namespace GaussianFoundations.Sheaf.Build
open Lin.Sub
variable {L : Lin} [World L] {ι κ : Type} [Finite ι] [Finite κ]

variable (L) in
/-- `L.Div → AddSubgroup ((ℕ → L.M) → L.M)`, as used in `Sheaf.Build.mem_order`, `Sheaf.Build.mem_values`. -/
abbrev Test := L.Div → AddSubgroup ((ℕ → L.M) → L.M)

/-- Construction for formal images used in `Sheaf.Build.mem_vanishing`, `Sheaf.Build.mem_order`. -/
def vanishing (V : L.Div) : AddSubgroup (Test L → (ℕ → L.M) → L.M) := ⨅ U ≤ V, .pi .univ fun t => t U

theorem mem_vanishing {V : L.Div} {x} : x ∈ vanishing V ↔ ∀ U ≤ V, ∀ t, x t ∈ t U := by
  simp only [vanishing, AddSubgroup.mem_iInf, AddSubgroup.mem_pi, Set.mem_univ, true_implies]

variable (L) in
/-- Construction for formal images used in `Sheaf.Build.factors`, `Sheaf.Build.mem_order`. -/
abbrev All : Lin := ⟨vanishing (0 : L.Div), fun _ => True, trivial, fun _ => id, fun _ _ => id, fun _ _ => id⟩

/-- Construction for formal images used in `Sheaf.Build.mem_order`, `Sheaf.Build.mem_values`. -/
def eval (t : Test L) (ω : ℕ → L.M) : (All L).M →+ L.M := .mk' (·.1 t ω) fun _ _ => rfl

/-- `⟨⨅ (t) (ω), X.group.comap ((eval t ω).compLeft ι), trivial⟩`, as used in `Sheaf.Build.mem_values`, `Sheaf.Build.values_top`. -/
def values (X : L.Sub ι) : (All L).Sub ι := ⟨⨅ (t) (ω), X.group.comap ((eval t ω).compLeft ι), trivial⟩

/-- Construction for formal images used in `Sheaf.Build.mem_order`, `Sheaf.Build.order_zero`. -/
def order (V : L.Div) : (All L).Sub Unit := ⟨(vanishing V).comap ((AddSubgroup.subtype _).comp (Pi.evalAddMonoidHom _ ())), trivial⟩

omit [Finite ι] in
theorem mem_values {X : L.Sub ι} {x} : x ∈ values X ↔ ∀ t ω, (fun i => eval t ω (x i)) ∈ X := by simp [values]; rfl
theorem mem_order {V : L.Div} {x} : x ∈ order V ↔ ∀ U ≤ V, ∀ t, (eval t · (x ())) ∈ t U := mem_vanishing

theorem eq_zero_iff {x : (All L).M} : x = 0 ↔ ∀ t ω, eval t ω x = 0 := by simp only [Subtype.ext_iff, funext_iff]; rfl

@[simp] theorem values_top : values (⊤ : L.Sub ι) = ⊤ := by ext; simp [mem_values]
@[simp] theorem values_bot : values (⊥ : L.Sub ι) = ⊥ := by
  ext; simp only [mem_values, mem_bot, funext_iff, Pi.zero_apply]
  exact ⟨fun h _ => eq_zero_iff.2 fun _ _ => h .., fun h _ _ i => eq_zero_iff.1 (h i) ..⟩
@[simp] theorem values_inf (X Y : L.Sub ι) : values (X ⊓ Y) = values X ⊓ values Y := by ext; simp [mem_values, forall_and]
@[simp] theorem values_comap (f : Mat κ ι) (X : L.Sub ι) : values (X.comap f) = (values X).comap f := by
  ext; simp only [mem_values, mem_comap, ← Mat.app_natural]
@[simp] theorem values_prod (X : L.Sub ι) (Y : L.Sub κ) : values (X.prod Y) = (values X).prod (values Y) := by simp [prod]
@[simp] theorem order_zero : order (0 : L.Div) = ⊤ := top_le_iff.1 fun x _ => (x ()).2
theorem order_anti {V V' : L.Div} (h : V ≤ V') : order V' ≤ order V := fun _ m => mem_order.2 fun U l => mem_order.1 m U (l.trans h)

/-- Construction for formal images used in `Sheaf.Build.image_map`, `Sheaf.Build.image_top`. -/
def image (p : Pres L ι) : (All L).Sub ι := (values p.X ⊓ box fun k => order (p.V k)).map p.f

theorem image_map (p : Pres L ι) (f : Mat ι κ) : image (p.map f) = (image p).map f := (Lin.Sub.map_map ..).symm
theorem image_top : image (.of (⊤ : L.Sub ι) Bdl.top) = ⊤ := by simp [image]

theorem image_fibre (p : Pres L ι) (g : Mat ι κ) (q : Pres L κ) : image (p.fibre g q) = image p ⊓ (image q).comap g := by
  simp only [image, ← map_fibre]; congr 1; ext; simp; tauto

theorem factors {p q : Pres L ι} (h : image p ≤ image q) : p.Factors q := by
  classical
  have := Fintype.ofFinite p.κ
  obtain ⟨π, onto⟩ : ∃ π : (ℕ → L.M) → p.X, π.Surjective := by
    obtain ⟨e, i⟩ := Countable.exists_injective_nat p.κ
    exact ⟨_, (Function.invFun_surjective Subtype.val_injective).comp i.surjective_comp_right⟩
  let row : (p.κ → ℤ) →+ (ℕ → L.M) → L.M := .mk' (fun r ω => ∑ k, r k • (π ω).1 k) fun _ _ => by ext; simp [add_smul, Finset.sum_add_distrib]
  let t : Test L := fun U => (AddSubgroup.pi {k | ¬U ≤ p.V k} fun _ => ⊥).map row
  have v k : Pi.single t (fun ω => (π ω).1 k) ∈ vanishing (p.V k) := mem_vanishing.2 fun U l s => by
    obtain rfl | n := eq_or_ne s t
    · exact ⟨Pi.single k 1, fun j hj => Pi.single_eq_of_ne (by rintro rfl; exact hj l) _, by ext; simp [row, Pi.single_apply]⟩
    · simp [n]
  let x k : (All L).M := ⟨_, mem_vanishing.2 fun U l => mem_vanishing.1 (v k) U (l.trans (p.nonneg k))⟩
  have ev s ω k : eval s ω (x k) = if s = t then (π ω).1 k else 0 := by simp [eval, x, Pi.single_apply, ite_apply]
  obtain ⟨y, hy, e⟩ := mem_map.1 <| h <| mem_map_of_mem (x := x) p.f <|
    mem_inf.2 ⟨mem_values.2 fun s ω => by by_cases n : s = t <;> simp [ev, n], mem_box.2 v⟩
  choose r zero hr using fun j => mem_order.1 (mem_box.1 hy.2 j) _ le_rfl t
  refine ⟨.ofEntries r, fun j z hz => ?_, fun z m => ?_⟩
  · rw [Mat.ofEntries_app]
    exact Finset.sum_eq_zero fun k _ => if l : q.V j ≤ p.V k then by simp [hz k (neg_le_neg l)] else by simp [show r j k = 0 from zero j k l]
  obtain ⟨ω, hω⟩ := onto ⟨z, m⟩
  have : (Mat.ofEntries r).app z = fun j => eval t ω (y j) := funext fun j => by simpa [row, hω] using congrFun (hr j) ω
  refine this ▸ ⟨mem_values.1 hy.1 t ω, funext fun i => ?_⟩
  rw [Mat.app_natural, e, ← Mat.app_natural]; simp [ev, hω]

variable (L) in
/-- Construction for formal images used in `Sheaf.Build.formal_le`, `Sheaf.Build.formal_top`. -/
def presented : Class (All L) where
  Mem A := ∃ p, image p = A
  top := ⟨_, image_top⟩
  inf := fun ⟨p, e⟩ ⟨q, e'⟩ => ⟨p.fibre 1 q, by rw [image_fibre, e, e', comap_one]⟩
  map {_ _ _ _ f _} := fun ⟨p, e⟩ => ⟨p.map f, by rw [image_map, e]⟩
  comap {_ _ _ _ f _} := fun ⟨p, e⟩ => ⟨(Pres.of ⊤ Bdl.top).fibre f p, by rw [image_fibre, e, image_top, top_inf_eq]⟩

/-- `(presented L).toLin (image p) ⟨p, rfl⟩`, as used in `Sheaf.Build.formal_le`, `Sheaf.Build.formal_top`. -/
def formal (p : Pres L ι) : (presented L).lin.Sub ι := (presented L).toLin (image p) ⟨p, rfl⟩

theorem exists_formal (A : (presented L).lin.Sub ι) : ∃ p, formal p = A :=
  let ⟨p, e⟩ := (presented L).incl_mem A; ⟨p, (presented L).incl_eq_iff.1 e⟩

theorem formal_le {p q : Pres L ι} : formal p ≤ formal q ↔ image p ≤ image q := .rfl
@[simp] theorem incl_formal (p : Pres L ι) : (presented L).incl (formal p) = image p := rfl
theorem formal_top : formal (.of (⊤ : L.Sub ι) Bdl.top) = ⊤ := (presented L).incl_eq_iff.1 image_top
theorem formal_map (p : Pres L ι) (f : Mat ι κ) : formal (p.map f) = (formal p).map f := (presented L).incl_eq_iff.1 (image_map p f)
theorem formal_fibre (p : Pres L ι) (g : Mat ι κ) (q : Pres L κ) : formal (p.fibre g q) = formal p ⊓ (formal q).comap g :=
  (presented L).incl_eq_iff.1 (image_fibre p g q)

/-- Structure for formal images with fields `val`, `top`, `map`, `fibre`. See `Sheaf.Build.PresentationReading.inf`. -/
structure PresentationReading (L : Lin) [World L] (L' : Lin) where
  /-- Field of `PresentationReading` used by `Sheaf.Build.PresentationReading.inf`, `Sheaf.Build.PresentationReading.exists_hom`. -/
  val {ι : Type} [Finite ι] : Pres L ι → L'.Sub ι
  top {ι : Type} [Finite ι] : val (.of (⊤ : L.Sub ι) Bdl.top) = ⊤
  map {ι κ : Type} [Finite ι] [Finite κ] (p : Pres L ι) (f : Mat ι κ) : val (p.map f) = (val p).map f
  fibre {ι κ : Type} [Finite ι] [Finite κ] (p : Pres L ι) (g : Mat ι κ) (q : Pres L κ) : val (p.fibre g q) = val p ⊓ (val q).comap g

theorem PresentationReading.inf {L' : Lin} (R : PresentationReading L L') (p q : Pres L ι) : R.val (p.fibre 1 q) = R.val p ⊓ R.val q := by rw [R.fibre, comap_one]

theorem PresentationReading.exists_hom {L' L'' : Lin} (R : PresentationReading L L') (S : PresentationReading L L'') (onto : ∀ {ι : Type} [Finite ι] (A : L'.Sub ι), ∃ p, R.val p = A)
    (h : ∀ {ι : Type} [Finite ι] (p q : Pres L ι), R.val p ≤ R.val q → S.val p ≤ S.val q) :
    ∃ φ : Hom L' L'', ∀ {ι : Type} [Finite ι] (p : Pres L ι), φ (R.val p) = S.val p := by
  obtain ⟨F, e⟩ : ∃ F : ∀ {ι : Type} [Finite ι], L'.Sub ι → L''.Sub ι, ∀ {ι : Type} [Finite ι] (p : Pres L ι), F (R.val p) = S.val p :=
    ⟨fun A => S.val (onto A).choose, fun p => (h _ _ (onto _).choose_spec.le).antisymm (h _ _ (onto _).choose_spec.ge)⟩
  refine ⟨.mk' F (fun A B => ?_) (fun f A => ?_) fun f A => ?_, e⟩ <;> obtain ⟨p, rfl⟩ := onto A
  · obtain ⟨q, rfl⟩ := onto B; rw [← R.inf, e, e, e, S.inf]
  · rw [← R.map, e, e, S.map]
  · rw [← top_inf_eq (comap f _), ← R.top, ← R.fibre, e, e, S.fibre, S.top, top_inf_eq]

theorem exists_sat : ∃ σ : Hom (presented L).lin L, ∀ {ι : Type} [Finite ι] (p : Pres L ι), σ (formal p) = p.X.map p.f :=
  PresentationReading.exists_hom ⟨formal, formal_top, formal_map, formal_fibre⟩
    ⟨fun p => p.X.map p.f, by simp, fun _ _ => (Lin.Sub.map_map ..).symm, fun _ _ _ => map_fibre ..⟩ exists_formal
    fun _ _ h => (factors h).map_le

/-- `(exists_formal A).choose.euler`, as used in `Sheaf.Build.euler_exact`, `Sheaf.Build.euler_formal`. -/
def euler (A : (presented L).lin.Sub ι) : ℝ := (exists_formal A).choose.euler

theorem euler_formal (p : Pres L ι) : euler (formal p) = p.euler :=
  have e := (exists_formal (formal p)).choose_spec
  have h := factors (formal_le.1 e.le)
  have h' := factors (formal_le.1 e.ge)
  (h'.euler_le h.map_le).antisymm (h.euler_le h'.map_le)

theorem euler_exact (f : Mat ι κ) (A : (presented L).lin.Sub ι) : euler (A ⊓ ker f) + euler (A.map f) = euler A := by
  obtain ⟨p, rfl⟩ := exists_formal A
  have : formal p ⊓ ker f = formal ⟨p.κ, p.V, (p.map f).K, p.f, p.nonneg, (p.map f).bundle_presentation_subspace⟩ := (presented L).incl_eq_iff.1 <| by
    simp only [Hom.map_inf, incl_formal, image, Hom.map_comap, Lax.map_bot, Pres.K, values_inf, values_comap, values_bot]
    rw [← map_inf_comap, comap_comap, inf_right_comm]
  have k : p.X ⊓ ker (f.comp p.f) ⊓ ker p.f = p.X ⊓ ker p.f := by ext; simp +contextual
  rw [this, ← formal_map]; simp only [euler_formal, Pres.euler, Pres.K, k]; ring

end GaussianFoundations.Sheaf.Build
