-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Ultralimits.Basic

noncomputable section
namespace GaussianFoundations
open Lin.Sub
variable {L : Lin} {ι κ α : Type} [Finite α]

/-- Structure for subquotient with fields `bot`, `top`, `lt`. See `Subquot.cls_app`. -/
structure Subquot (L : Lin) (α : Type) where
  /-- Field of `Subquot` used by `Subquot.lift_bot`, `Subquot.bot_le_top`. -/
  bot : L.Sub α
  /-- Field of `Subquot` used by `Subquot.lift_top`, `Subquot.bot_le_top`. -/
  top : L.Sub α
  lt : bot < top

namespace Subquot
variable (S : Subquot L α)

variable (α) in
/-- Construction for subquotient used in `Subquot.mat_app`, `Subquot.flat_app`. -/
def mat (f : Mat ι κ) : Mat (ι × α) (κ × α) := .of (fun x p => f.app (fun i => x (i, p.2)) p.1) fun _ _ _ => f.app_natural ..

omit [Finite α] in
@[simp] theorem mat_app {M : Type} [AddCommGroup M] (f : Mat ι κ) (x : ι × α → M) :
    (mat α f).app x = fun p => f.app (fun i => x (i, p.2)) p.1 := Mat.of_app ..

/-- Construction for subquotient used in `Subquot.lin`. -/
def Elem : Type := S.top.group ⧸ S.bot.group.addSubgroupOf S.top.group deriving AddCommGroup

/-- Construction for subquotient used in `Subquot.flat_app`, `Subquot.flat_mem`. -/
def flat : (ι → S.top) →+ (ι × α → L.M) := .mk' (fun t p => (t p.1).1 p.2) fun _ _ => rfl

private def proj : (ι → S.top) →+ (ι → S.Elem) := (QuotientAddGroup.mk' _ : S.top →+ S.Elem).compLeft ι

omit [Finite α] in
theorem flat_injective : Function.Injective (S.flat (ι := ι)) := fun _ _ h => funext fun i => Subtype.ext (funext fun a => congrFun h (i, a))

omit [Finite α] in
theorem flat_app (f : Mat ι κ) (t) : S.flat (f.app t) = (mat α f).app (S.flat t) := by
  rw [mat_app]; exact funext fun p => (f.app_natural (.mk' (fun x : S.top => x.1 p.2) fun _ _ => rfl) t p.1).symm

omit [Finite α] in
private theorem proj_app (f : Mat ι κ) (t) : S.proj (f.app t) = f.app (S.proj t) :=
  funext fun k => (f.app_natural (QuotientAddGroup.mk' _ : S.top →+ S.Elem) t k).symm

omit [Finite α] in
private theorem proj_surjective : Function.Surjective (S.proj (ι := ι)) := (QuotientAddGroup.mk'_surjective _).comp_left

private def up (A : AddSubgroup (ι → S.Elem)) : AddSubgroup (ι × α → L.M) := (A.comap S.proj).map S.flat

variable [Finite ι] [Finite κ]

theorem mem_top_right {x} : x ∈ S.top.right ι ↔ ∃ t, S.flat t = x :=
  mem_right.trans ⟨fun h => ⟨fun i => ⟨_, h i⟩, rfl⟩, by rintro ⟨t, rfl⟩ i; exact (t i).2⟩

theorem flat_mem (t) : S.flat t ∈ S.top.right ι := S.mem_top_right.2 ⟨t, rfl⟩

theorem bot_le_top : S.bot.right ι ≤ S.top.right ι := fun _ h => mem_right.2 fun i => S.lt.le (mem_right.1 h i)

private theorem proj_eq_zero {t} : S.proj t = 0 ↔ S.flat t ∈ S.bot.right ι := by
  rw [mem_right, funext_iff]; exact forall_congr' fun i => QuotientAddGroup.eq_zero_iff (G := S.top.group) _

private theorem up_top : S.up ⊤ = (S.top.right ι).group := by ext; rw [mem_group, mem_top_right]; simp [up]

omit [Finite ι] in
private theorem up_map (f : Mat ι κ) (A) : S.up (A.map f.app) = (S.up A).map (mat α f).app ⊔ (S.bot.right κ).group := by
  refine le_antisymm ?_ (sup_le ?_ fun x h => ?_)
  · rintro _ ⟨t, ⟨y, h, e⟩, rfl⟩
    obtain ⟨u, rfl⟩ := S.proj_surjective y
    exact AddSubgroup.mem_sup.2 ⟨_, ⟨_, ⟨u, h, rfl⟩, rfl⟩, _, (S.proj_eq_zero (t := t - f.app u)).1 (by simp [proj_app, e]), by simp [flat_app]⟩
  · rintro _ ⟨_, ⟨t, h, rfl⟩, rfl⟩; exact ⟨f.app t, ⟨_, h, (proj_app ..).symm⟩, flat_app ..⟩
  · obtain ⟨t, rfl⟩ := S.mem_top_right.1 (S.bot_le_top h)
    exact ⟨t, ⟨0, zero_mem A, by simp [S.proj_eq_zero.2 h]⟩, rfl⟩

omit [Finite κ] in
private theorem up_comap (f : Mat ι κ) (A) : S.up (A.comap f.app) = (S.up A).comap (mat α f).app ⊓ (S.top.right ι).group := by
  refine le_antisymm ?_ fun x ⟨⟨u, h, e⟩, m⟩ => ?_
  · rintro _ ⟨t, h, rfl⟩; exact ⟨⟨f.app t, by simpa [proj_app] using h, flat_app ..⟩, S.flat_mem t⟩
  · obtain ⟨t, rfl⟩ := S.mem_top_right.1 m
    obtain rfl := S.flat_injective (e.trans (flat_app ..).symm)
    exact ⟨t, by simpa [proj_app] using h, rfl⟩

/-- Construction for subquotient used in `Subquot.cls_app`, `Subquot.lift_le`. -/
def lin : Lin where
  M := S.Elem
  IsSub A := L.IsSub (S.up A)
  top {ι} _ := S.up_top (ι := ι) ▸ (S.top.right ι).isSub
  inf h h' := (congrArg L.IsSub (AddSubgroup.map_inf _ _ _ S.flat_injective)).mpr (L.inf h h')
  map f A h := S.up_map f A ▸ (map (mat α f) ⟨_, h⟩ ⊔ S.bot.right _).isSub
  comap f A h := S.up_comap f A ▸ (comap (mat α f) ⟨_, h⟩ ⊓ S.top.right _).isSub

/-- `S.proj`, as used in `Subquot.cls_app`, `Subquot.cls_eq_zero`. -/
def cls : (ι → S.top) →+ (ι → S.lin.M) := S.proj

omit [Finite ι] in
theorem cls_surjective : Function.Surjective (S.cls (ι := ι)) := S.proj_surjective
omit [Finite ι] [Finite κ] in
theorem cls_app (f : Mat ι κ) (t) : S.cls (f.app t) = f.app (S.cls t) := S.proj_app f t
theorem cls_eq_zero {t} : S.cls t = 0 ↔ S.flat t ∈ S.bot.right ι := S.proj_eq_zero

/-- `⟨S.up Y.group, Y.isSub⟩`, as used in `Subquot.lift_le`, `Subquot.le_lift`. -/
def lift {ι : Type} (Y : S.lin.Sub ι) : L.Sub (ι × α) := ⟨S.up Y.group, Y.isSub⟩

variable (Y Z : S.lin.Sub ι)

omit [Finite ι] in
theorem mem_lift {x} : x ∈ S.lift Y ↔ ∃ t, S.cls t ∈ Y ∧ S.flat t = x := .rfl
omit [Finite ι] in
@[simp] theorem flat_mem_lift {t} : S.flat t ∈ S.lift Y ↔ S.cls t ∈ Y := by simp [mem_lift, S.flat_injective.eq_iff]

omit [Finite ι] in
@[simp] theorem lift_le_iff {Y Z : S.lin.Sub ι} : S.lift Y ≤ S.lift Z ↔ Y ≤ Z :=
  (AddSubgroup.map_le_map_iff_of_injective S.flat_injective).trans (AddSubgroup.comap_le_comap_of_surjective S.proj_surjective)

omit [Finite ι] in
@[simp] theorem lift_inj {Y Z : S.lin.Sub ι} : S.lift Y = S.lift Z ↔ Y = Z := by simp only [le_antisymm_iff, lift_le_iff]
@[simp] theorem lift_top : S.lift ⊤ = S.top.right ι := ext (AddSubgroup.ext_iff.1 S.up_top)

@[simp] theorem lift_bot : S.lift ⊥ = S.bot.right ι := by
  refine le_antisymm (by rintro _ ⟨t, h, rfl⟩; exact S.cls_eq_zero.1 h) fun x h => ?_
  obtain ⟨t, rfl⟩ := S.mem_top_right.1 (S.bot_le_top h)
  exact ⟨t, S.cls_eq_zero.2 h, rfl⟩

@[simp] theorem lift_inf : S.lift (Y ⊓ Z) = S.lift Y ⊓ S.lift Z :=
  ext (AddSubgroup.ext_iff.1 (AddSubgroup.map_inf (Y.group.comap S.cls) (Z.group.comap S.cls) _ S.flat_injective))

@[simp] theorem lift_sup : S.lift (Y ⊔ Z) = S.lift Y ⊔ S.lift Z := by
  have := AddSubgroup.map_sup (Y.group.comap S.cls) (Z.group.comap S.cls) S.flat
  rw [AddSubgroup.comap_sup_eq _ _ _ S.cls_surjective] at this; exact ext (AddSubgroup.ext_iff.1 this)

theorem lift_map (f : Mat ι κ) : S.lift (Y.map f) = (S.lift Y).map (mat α f) ⊔ S.bot.right κ :=
  ext (AddSubgroup.ext_iff.1 (S.up_map f Y.group))

theorem lift_comap (f : Mat κ ι) : S.lift (Y.comap f) = (S.lift Y).comap (mat α f) ⊓ S.top.right κ :=
  ext (AddSubgroup.ext_iff.1 (S.up_comap f Y.group))

@[simp] theorem lift_le : S.lift Y ≤ S.top.right ι := S.lift_top (ι := ι) ▸ S.lift_le_iff.2 le_top
@[simp] theorem le_lift : S.bot.right ι ≤ S.lift Y := S.lift_bot (ι := ι) ▸ S.lift_le_iff.2 bot_le

private theorem up_induce (X : L.Sub (ι × α)) : S.up ((X.group.comap S.flat).map S.proj) = (X ⊓ S.top.right ι ⊔ S.bot.right ι).group := by
  rw [up, AddSubgroup.comap_map_eq, AddSubgroup.map_sup, AddSubgroup.map_comap_eq, inf_comm, ← S.lift_bot, ← S.lift_top,
    AddMonoidHom.range_eq_map]; rfl

/-- Construction for subquotient used in `Subquot.mem_induce`, `Subquot.induce_top`. -/
def induce (X : L.Sub (ι × α)) : S.lin.Sub ι :=
  ⟨(X.group.comap S.flat).map S.cls, (congrArg L.IsSub (S.up_induce X)).mpr (Lin.Sub.isSub _)⟩

variable {X X' : L.Sub (ι × α)}

theorem mem_induce {y} : y ∈ S.induce X ↔ ∃ t, S.flat t ∈ X ∧ S.cls t = y := .rfl

theorem lift_induce (X : L.Sub (ι × α)) : S.lift (S.induce X) = X ⊓ S.top.right ι ⊔ S.bot.right ι :=
  ext (AddSubgroup.ext_iff.1 (S.up_induce X))

theorem lift_induce' (X : L.Sub (ι × α)) : S.lift (S.induce X) = (X ⊔ S.bot.right ι) ⊓ S.top.right ι := by
  rw [lift_induce, sup_comm, sup_comm X, sup_inf_assoc_of_le _ S.bot_le_top]

theorem lift_induce_of_le (h : S.bot.right ι ≤ X) (h' : X ≤ S.top.right ι) : S.lift (S.induce X) = X := by simp [lift_induce, h, h']
@[simp] theorem induce_lift : S.induce (S.lift Y) = Y := S.lift_inj.1 (S.lift_induce_of_le (by simp) (by simp))

/-- Construction for subquotient in terms of `Lin`, `Subquot`. -/
def orderIso (ι : Type) [Finite ι] : S.lin.Sub ι ≃o Set.Icc (S.bot.right ι) (S.top.right ι) where
  toFun Y := ⟨S.lift Y, by simp⟩
  invFun X := S.induce X.1
  left_inv := S.induce_lift
  right_inv X := Subtype.ext (S.lift_induce_of_le X.2.1 X.2.2)
  map_rel_iff' := S.lift_le_iff

theorem induce_le_iff {Y} : S.induce X ≤ Y ↔ X ⊓ S.top.right ι ≤ S.lift Y := by rw [← S.lift_le_iff, lift_induce]; simp
theorem le_induce_iff {Y} : Y ≤ S.induce X ↔ S.lift Y ≤ X ⊔ S.bot.right ι := by rw [← S.lift_le_iff, lift_induce']; simp
@[gcongr] theorem induce_mono (h : X ≤ X') : S.induce X ≤ S.induce X' := fun _ ⟨t, m, e⟩ => ⟨t, h m, e⟩
@[simp] theorem induce_top : S.induce (⊤ : L.Sub (ι × α)) = ⊤ := top_unique (S.le_induce_iff.2 (by simp))
@[simp] theorem induce_bot : S.induce (⊥ : L.Sub (ι × α)) = ⊥ := bot_unique (S.induce_le_iff.2 (by simp))

theorem cls_mem_induce {t} : S.cls t ∈ S.induce X ↔ S.flat t ∈ X ⊔ S.bot.right ι := by
  rw [← flat_mem_lift, lift_induce', mem_inf, and_iff_left (S.flat_mem t)]

theorem induce_sup (h : X ≤ S.top.right ι) (X') : S.induce (X ⊔ X') = S.induce X ⊔ S.induce X' := by
  rw [← S.lift_inj]; simp only [lift_sup, lift_induce, sup_inf_assoc_of_le _ h, inf_eq_left.2 h]; order

theorem induce_inf (h : S.bot.right ι ≤ X) (X') : S.induce (X ⊓ X') = S.induce X ⊓ S.induce X' := by
  rw [← S.lift_inj]; simp only [lift_inf, lift_induce', inf_sup_assoc_of_le _ h, sup_eq_left.2 h]; order

theorem induce_le_comap {f : Mat ι κ} {X' : L.Sub (κ × α)} (h : X ≤ X'.comap (mat α f)) : S.induce X ≤ (S.induce X').comap f := by
  rintro _ ⟨t, m, rfl⟩; exact S.mem_induce.2 ⟨f.app t, S.flat_app f t ▸ h m, S.cls_app f t⟩

theorem induce_map (f : Mat ι κ) (h : X ≤ S.top.right ι) : S.induce (X.map (mat α f)) = (S.induce X).map f := by
  refine le_antisymm ?_ (map_le_iff.2 (S.induce_le_comap (map_le_iff.1 le_rfl)))
  rintro _ ⟨u, ⟨x, m, e⟩, rfl⟩
  obtain ⟨t, rfl⟩ := S.mem_top_right.1 (h m)
  exact ⟨_, ⟨t, m, rfl⟩, by rw [← cls_app, S.flat_injective ((flat_app ..).trans e)]⟩

theorem induce_comap (f : Mat κ ι) (h : S.bot.right ι ≤ X) : S.induce (X.comap (mat α f)) = (S.induce X).comap f := by
  refine le_antisymm (S.induce_le_comap le_rfl) fun y m => ?_
  obtain ⟨t, rfl⟩ := S.cls_surjective y
  rw [mem_comap, ← cls_app, cls_mem_induce, sup_eq_left.2 h, flat_app] at m
  exact ⟨t, m, rfl⟩

/-- Construction for subquotient used in `Subquot.lax_apply`, `Subquot.rk_lax`. -/
def lax : Lax L S.lin where
  toFun X := S.induce (X.left α)
  map_top := by intros; rw [← S.induce_top]; congr 1; ext; simp
  map_bot := by intros; rw [← S.induce_bot]; congr 1; ext; simpa [funext_iff] using forall_comm
  le_comap h := S.induce_le_comap fun x m => by simpa using fun a => mem_comap.1 (h (mem_left.1 m a))

theorem lax_apply (X : L.Sub ι) : S.lax X = S.induce (X.left α) := rfl

end Subquot
end GaussianFoundations
