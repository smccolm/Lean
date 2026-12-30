-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import Mathlib

noncomputable section
namespace GaussianFoundations
variable {ι κ μ α : Type} {M N : Type} [AddCommGroup M] [AddCommGroup N]

/-- Structure for linear algebra with fields `row`. See `sup_eq_map`. -/
structure Mat (ι κ : Type) where
  /-- Field of `Mat` used by `Mat.row_injective`, `Mat.app_single`. -/
  row : κ → ι →₀ ℤ

namespace Mat

/-- Construction for linear algebra used in `Mat.of_app`, `Mat.one_app`. -/
def app (f : Mat ι κ) : (ι → M) →+ (κ → M) where
  toFun x k := Finsupp.linearCombination ℤ x (f.row k)
  map_zero' := by ext; simp
  map_add' x y := by ext; simp [Finsupp.linearCombination_apply, Finsupp.sum_add]

theorem app_natural (f : Mat ι κ) (g : M →+ N) (x : ι → M) (k : κ) : f.app (fun i => g (x i)) k = g (f.app x k) := by
  simp [app, Finsupp.linearCombination_apply, map_finsuppSum]

/-- Construction for linear algebra used in `Mat.of_app`, `Mat.comp`. -/
def of (F : ∀ {M : Type} [AddCommGroup M], (ι → M) → κ → M)
    (_ : ∀ {M N : Type} [AddCommGroup M] [AddCommGroup N] (g : M →+ N) (x : ι → M) (k : κ),
      F (fun i => g (x i)) k = g (F x k) := by intros; first | rfl | (simp [apply_ite]; done) | aesop) : Mat ι κ :=
  ⟨F fun i => Finsupp.single i 1⟩

@[simp] theorem of_app (F : ∀ {M : Type} [AddCommGroup M], (ι → M) → κ → M) (h) (x : ι → M) : (of @F @h).app x = F x := by
  ext k
  simpa [app, of] using (h (Finsupp.linearCombination ℤ x).toAddMonoidHom (fun i => Finsupp.single i 1) k).symm

/-- Construction for linear algebra used in `Mat.comp_app`, `Lin.Sub.map_map`. -/
def comp (g : Mat κ μ) (f : Mat ι κ) : Mat ι μ :=
  of (fun x => g.app (f.app x)) fun h x k => by simp only [← app_natural]

@[simp] theorem comp_app (g : Mat κ μ) (f : Mat ι κ) (x : ι → M) : (g.comp f).app x = g.app (f.app x) := of_app ..

/-- Construction for linear algebra used in `Mat.pull_app`, `Mat.isSum_pull`. -/
def pull (e : κ → ι) : Mat ι κ := of fun x k => x (e k)

@[simp] theorem pull_app (e : κ → ι) (x : ι → M) : (pull e).app x = fun k => x (e k) := of_app ..

/-- `pull .inl`, as used in `sup_eq_map`, `Lin.Sub.sup_eq_map`. -/
abbrev fst : Mat (ι ⊕ κ) ι := pull .inl
/-- `pull .inr`, as used in `sup_eq_map`, `Lin.Sub.sup_eq_map`. -/
abbrev snd : Mat (ι ⊕ κ) κ := pull .inr

/-- `⟨Sum.elim f.row g.row⟩`, as used in `Mat.pair_app`, `Mat.Integral.pair`. -/
def pair (f : Mat ι κ) (g : Mat ι μ) : Mat ι (κ ⊕ μ) := ⟨Sum.elim f.row g.row⟩

@[simp] theorem pair_app (f : Mat ι κ) (g : Mat ι μ) (x : ι → M) : (pair f g).app x = Sum.elim (f.app x) (g.app x) := by
  ext (k | k) <;> rfl

instance instOne : One (Mat ι ι) := ⟨pull id⟩
instance instZero : Zero (Mat ι κ) := ⟨of fun _ _ => 0⟩
instance instAdd : Add (Mat ι κ) := ⟨fun f g => ⟨f.row + g.row⟩⟩
instance instNeg : Neg (Mat ι κ) := ⟨fun f => ⟨-f.row⟩⟩
instance instSub : Sub (Mat ι κ) := ⟨fun f g => ⟨f.row - g.row⟩⟩

@[simp] theorem one_app (x : ι → M) : (1 : Mat ι ι).app x = x := pull_app id x
@[simp] theorem zero_app (x : ι → M) : (0 : Mat ι κ).app x = 0 := of_app ..
@[simp] theorem add_app (f g : Mat ι κ) (x : ι → M) : (f + g).app x = f.app x + g.app x := by ext; exact map_add (Finsupp.linearCombination ℤ x) ..
@[simp] theorem neg_app (f : Mat ι κ) (x : ι → M) : (-f).app x = -f.app x := by ext; exact map_neg (Finsupp.linearCombination ℤ x) ..
@[simp] theorem sub_app (f g : Mat ι κ) (x : ι → M) : (f - g).app x = f.app x - g.app x := by ext; exact map_sub (Finsupp.linearCombination ℤ x) ..

/-- `pair 1 0`, as used in `Lin.Sub.map_inl`, `Lin.Sub.comap_inl_prod`. -/
abbrev inl : Mat ι (ι ⊕ κ) := pair 1 0
/-- `pair 0 1`, as used in `Lin.Sub.map_inr`, `Lin.Sub.comap_inr_prod`. -/
abbrev inr : Mat κ (ι ⊕ κ) := pair 0 1

/-- Construction for linear algebra used in `Mat.extend_app`, `Mat.Integral.extend`. -/
def extend (e : ι → κ) : Mat ι κ :=
  of (fun x => Function.extend e x 0) fun g x k => by classical simp only [Function.extend_def]; split <;> simp

@[simp] theorem extend_app (e : ι → κ) (x : ι → M) : (extend e).app x = Function.extend e x 0 := of_app ..

end Mat

/-- Structure for linear algebra with fields including `M`, `IsSub`, `top`, `inf`. See `Lin.Sub.gc`. -/
structure Lin where
  /-- Field of `Lin` used by `Lin.Sub.mem_mk`, `Lin.Sub.mem_pi`. -/
  M : Type
  [group : AddCommGroup M]
  /-- Field of `Lin` used by `Lin.Sub.mem_mk`, `Class.lin`. -/
  IsSub : ∀ {ι : Type}, AddSubgroup (ι → M) → Prop
  top {ι : Type} [Finite ι] : IsSub (⊤ : AddSubgroup (ι → M))
  inf {ι : Type} [Finite ι] {X Y : AddSubgroup (ι → M)} : IsSub X → IsSub Y → IsSub (X ⊓ Y)
  map {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X : AddSubgroup (ι → M)} : IsSub X → IsSub (X.map f.app)
  comap {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X : AddSubgroup (κ → M)} : IsSub X → IsSub (X.comap f.app)

attribute [instance] Lin.group

/-- Structure for linear algebra with fields `group`, `isSub`. See `Lin.Sub.gc`. -/
structure Lin.Sub (L : Lin) (ι : Type) where
  /-- Field of `Sub` used by `Lin.Sub.mem_group`, `Cube.Space.Centre.rank_eq`. -/
  group : AddSubgroup (ι → L.M)
  isSub : L.IsSub group

namespace Lin.Sub
variable {L : Lin}

instance : SetLike (L.Sub ι) (ι → L.M) where
  coe X := X.group
  coe_injective := by rintro ⟨X, _⟩ ⟨Y, _⟩ h; congr; exact SetLike.coe_injective h

instance : PartialOrder (L.Sub ι) := .ofSetLike (L.Sub ι) (ι → L.M)

instance : AddSubgroupClass (L.Sub ι) (ι → L.M) where
  add_mem {X} := X.group.add_mem
  zero_mem X := X.group.zero_mem
  neg_mem {X} := X.group.neg_mem

@[ext] theorem ext {X Y : L.Sub ι} (h : ∀ x, x ∈ X ↔ x ∈ Y) : X = Y := SetLike.ext h
@[simp] theorem mem_group {X : L.Sub ι} {x} : x ∈ X.group ↔ x ∈ X := .rfl
@[simp] theorem mem_mk {X : AddSubgroup (ι → L.M)} {h x} : x ∈ (⟨X, h⟩ : L.Sub ι) ↔ x ∈ X := .rfl
@[simp] theorem fun_zero_mem (X : L.Sub ι) : (fun _ => 0) ∈ X := zero_mem X

variable [Finite ι] [Finite κ] [Finite μ] [Finite α]

/-- `⟨X.group.map f.app, L.map f X.isSub⟩`, as used in `Lin.Sub.mem_map`, `Lin.Sub.map_sup`. -/
def map (f : Mat ι κ) (X : L.Sub ι) : L.Sub κ := ⟨X.group.map f.app, L.map f X.isSub⟩

/-- `⟨X.group.comap f.app, L.comap f X.isSub⟩`, as used in `Lin.Sub.mem_comap`, `Lin.Sub.comap_inf`. -/
def comap (f : Mat ι κ) (X : L.Sub κ) : L.Sub ι := ⟨X.group.comap f.app, L.comap f X.isSub⟩

@[simp] theorem mem_map {f : Mat ι κ} {X : L.Sub ι} {y} : y ∈ X.map f ↔ ∃ x ∈ X, f.app x = y := .rfl
@[simp] theorem mem_comap {f : Mat ι κ} {X : L.Sub κ} {x} : x ∈ X.comap f ↔ f.app x ∈ X := .rfl

omit [Finite ι] in
theorem _root_.GaussianFoundations.sup_eq_map (X Y : AddSubgroup (ι → M)) :
    X ⊔ Y = (X.comap Mat.fst.app ⊓ Y.comap Mat.snd.app).map (Mat.fst + Mat.snd).app := by
  ext z
  simp only [AddSubgroup.mem_sup, AddSubgroup.mem_map, AddSubgroup.mem_inf, AddSubgroup.mem_comap, Mat.pull_app, Mat.add_app]
  exact ⟨fun ⟨x, hx, y, hy, h⟩ => ⟨Sum.elim x y, ⟨hx, hy⟩, h⟩, fun ⟨x, h, e⟩ => ⟨_, h.1, _, h.2, e⟩⟩

instance : Lattice (L.Sub ι) where
  inf X Y := ⟨X.group ⊓ Y.group, L.inf X.isSub Y.isSub⟩
  sup X Y := ⟨X.group ⊔ Y.group, by rw [GaussianFoundations.sup_eq_map]; exact L.map _ (L.inf (L.comap _ X.isSub) (L.comap _ Y.isSub))⟩
  inf_le_left _ _ _ h := h.1
  inf_le_right _ _ _ h := h.2
  le_inf _ _ _ h h' _ hx := ⟨h hx, h' hx⟩
  le_sup_left X Y := le_sup_left (a := X.group)
  le_sup_right X Y := le_sup_right (a := X.group)
  sup_le X Y Z := sup_le (a := X.group) (b := Y.group) (c := Z.group)

instance : BoundedOrder (L.Sub ι) where
  top := ⟨⊤, L.top⟩
  bot := ⟨⊥, by convert L.map (0 : Mat ι ι) L.top; ext; simp [eq_comm]⟩
  le_top _ _ _ := trivial
  bot_le X := bot_le (a := X.group)

variable {X Y : L.Sub ι} {x : ι → L.M}

@[simp] theorem mem_inf : x ∈ X ⊓ Y ↔ x ∈ X ∧ x ∈ Y := .rfl
theorem mem_sup : x ∈ X ⊔ Y ↔ ∃ a ∈ X, ∃ b ∈ Y, a + b = x := AddSubgroup.mem_sup
@[simp] theorem mem_top : x ∈ (⊤ : L.Sub ι) := trivial
@[simp] theorem mem_bot : x ∈ (⊥ : L.Sub ι) ↔ x = 0 := .rfl

instance instIsModularLattice : IsModularLattice (L.Sub ι) :=
  ⟨fun {X} Y {Z} h => IsModularLattice.sup_inf_le_assoc_of_le (x := X.group) Y.group (z := Z.group) h⟩

@[simp] theorem mem_finsetInf {β : Type*} {s : Finset β} {X : β → L.Sub ι} : x ∈ s.inf X ↔ ∀ a ∈ s, x ∈ X a := by
  induction s using Finset.cons_induction <;> simp [*]

/-- `(@Finset.univ α (.ofFinite α)).inf X`, as used in `Lin.Sub.mem_inter`, `Lin.Sub.inter_le`. -/
def inter (X : α → L.Sub ι) : L.Sub ι := (@Finset.univ α (.ofFinite α)).inf X

@[simp] theorem mem_inter {X : α → L.Sub ι} : x ∈ inter X ↔ ∀ a, x ∈ X a := by simp [inter]

/-- `comap f ⊥`, as used in `Lin.Sub.comap_map`, `Lin.Sub.map_fst_fibre`. -/
abbrev ker (f : Mat ι κ) : L.Sub ι := comap f ⊥

/-- `X.comap (.pull e)`, as used in `Lin.Sub.mem_reindex`, `Lin.Sub.reindex_inf`. -/
def reindex (e : ι ≃ κ) (X : L.Sub ι) : L.Sub κ := X.comap (.pull e)

/-- `X.comap .fst ⊓ Y.comap .snd`, as used in `Lin.Sub.mem_prod`, `Lin.Sub.sup_eq_map`. -/
def prod (X : L.Sub ι) (Y : L.Sub κ) : L.Sub (ι ⊕ κ) := X.comap .fst ⊓ Y.comap .snd

/-- Construction for linear algebra used in `Lin.Sub.mem_pi`, `Lin.Sub.pi_top`. -/
def pi (X : α → L.Sub ι) : L.Sub (α × ι) := inter fun a => (X a).comap (.pull (a, ·))

/-- Construction for linear algebra used in `Lin.Sub.mem_sigma`, `Lin.Sub.sigma_top`. -/
def sigma {ι : α → Type} [∀ a, Finite (ι a)] (X : ∀ a, L.Sub (ι a)) : L.Sub (Σ a, ι a) :=
  inter fun a => (X a).comap (.pull (⟨a, ·⟩))

/-- Construction for linear algebra used in `Lin.Sub.mem_left`, `Lin.Sub.pow_left`. -/
def left (κ : Type) [Finite κ] (X : L.Sub ι) : L.Sub (ι × κ) := inter fun k => X.comap (.pull (·, k))

/-- Construction for linear algebra used in `Lin.Sub.mem_right`, `Lin.Sub.pow_right`. -/
def right (ι : Type) [Finite ι] (Y : L.Sub κ) : L.Sub (ι × κ) := pi fun _ => Y

/-- Construction for linear algebra used in `Lin.Sub.mem_pow`, `Lin.Sub.pow_sum`. -/
def pow (ι : Type) [Finite ι] (Q : L.Sub Unit) : L.Sub ι := inter fun i => Q.comap (.pull fun _ => i)

/-- `X.left κ ⊓ Y.right ι`, as used in `Lin.Sub.mem_tens`, `Lin.Sub.tens_top`. -/
def tens (X : L.Sub ι) (Y : L.Sub κ) : L.Sub (ι × κ) := X.left κ ⊓ Y.right ι

@[simp] theorem mem_reindex {e : ι ≃ κ} {x} : x ∈ X.reindex e ↔ (fun i => x (e i)) ∈ X := by simp [reindex]
@[simp] theorem mem_prod {Y : L.Sub κ} {x} : x ∈ X.prod Y ↔ (fun i => x (.inl i)) ∈ X ∧ (fun k => x (.inr k)) ∈ Y := by simp [prod]
@[simp] theorem mem_pi {X : α → L.Sub ι} {x} : x ∈ pi X ↔ ∀ a, (fun i => x (a, i)) ∈ X a := by simp [pi]
@[simp] theorem mem_sigma {ι : α → Type} [∀ a, Finite (ι a)] {X : ∀ a, L.Sub (ι a)} {x} :
    x ∈ sigma X ↔ ∀ a, (fun i => x ⟨a, i⟩) ∈ X a := by simp [sigma]
@[simp] theorem mem_left {x} : x ∈ X.left κ ↔ ∀ k, (fun i => x (i, k)) ∈ X := by simp [left]
@[simp] theorem mem_right {x} : x ∈ X.right κ ↔ ∀ k, (fun i => x (k, i)) ∈ X := by simp [right]
@[simp] theorem mem_pow {Q : L.Sub Unit} : x ∈ Q.pow ι ↔ ∀ i, (fun _ => x i) ∈ Q := by simp [pow]
@[simp] theorem mem_tens {Y : L.Sub κ} {x} :
    x ∈ X.tens Y ↔ (∀ k, (fun i => x (i, k)) ∈ X) ∧ ∀ i, (fun k => x (i, k)) ∈ Y := by simp [tens]

theorem gc (f : Mat ι κ) : GaloisConnection (map (L := L) f) (comap f) := fun X Y =>
  ⟨fun h x hx => h ⟨x, hx, rfl⟩, by rintro h _ ⟨x, hx, rfl⟩; exact h hx⟩
theorem map_le_iff {f : Mat ι κ} {Y : L.Sub κ} : X.map f ≤ Y ↔ X ≤ Y.comap f := gc f X Y
@[gcongr] theorem map_mono (f : Mat ι κ) (h : X ≤ Y) : X.map f ≤ Y.map f := (gc f).monotone_l h
@[gcongr] theorem comap_mono (f : Mat κ ι) (h : X ≤ Y) : X.comap f ≤ Y.comap f := (gc f).monotone_u h
theorem map_sup (f : Mat ι κ) (X Y : L.Sub ι) : (X ⊔ Y).map f = X.map f ⊔ Y.map f := (gc f).l_sup
theorem comap_inf (f : Mat κ ι) (X Y : L.Sub ι) : (X ⊓ Y).comap f = X.comap f ⊓ Y.comap f := rfl
@[simp] theorem map_bot (f : Mat ι κ) : (⊥ : L.Sub ι).map f = ⊥ := (gc f).l_bot
@[simp] theorem comap_top (f : Mat ι κ) : (⊤ : L.Sub κ).comap f = ⊤ := rfl
@[simp] theorem map_one (X : L.Sub ι) : X.map 1 = X := by ext; simp
@[simp] theorem comap_one (X : L.Sub ι) : X.comap 1 = X := by ext; simp
theorem map_map (f : Mat ι κ) (g : Mat κ μ) (X : L.Sub ι) : (X.map f).map g = X.map (g.comp f) := by ext; simp
theorem comap_comap (f : Mat ι κ) (g : Mat κ μ) (X : L.Sub μ) : (X.comap g).comap f = X.comap (g.comp f) := by ext; simp

theorem map_inf_comap (f : Mat ι κ) (X : L.Sub ι) (Y : L.Sub κ) : (X ⊓ Y.comap f).map f = X.map f ⊓ Y := by ext; aesop

theorem comap_map (f : Mat ι κ) (X : L.Sub ι) : (X.map f).comap f = X ⊔ ker f :=
  le_antisymm (fun x ⟨y, hy, e⟩ => mem_sup.2 ⟨y, hy, x - y, by simp [e], by simp⟩) (sup_le ((gc f).le_u_l X) (comap_mono f bot_le))

theorem sup_eq_map (X Y : L.Sub ι) : X ⊔ Y = (X.prod Y).map (.fst + .snd) :=
  ext fun x => SetLike.ext_iff.1 (GaussianFoundations.sup_eq_map X.group Y.group) x

/-- Conditions for linear algebra with fields `out`. See `Mat.isSum_pull`. -/
structure _root_.GaussianFoundations.Mat.IsSum {κ : α → Type} (p : ∀ a, Mat ι (κ a)) : Prop where
  out : ∃ s : ∀ a, Mat (κ a) ι, ∀ (M : Type) [AddCommGroup M], (∀ a (x : κ a → M), (p a).app ((s a).app x) = x) ∧
    (∀ a b (x : κ a → M), b ≠ a → (p b).app ((s a).app x) = 0) ∧ ∀ x : ι → M, ∑ᶠ a, (s a).app ((p a).app x) = x

omit [Finite ι] in
theorem _root_.GaussianFoundations.Mat.isSum_pull {κ : α → Type} (e : ∀ a, κ a → ι) (he : Function.Bijective fun k : Σ a, κ a => e k.1 k.2) :
    Mat.IsSum fun a => Mat.pull (e a) := by
  have inj a : (e a).Injective := fun k l h => by simpa using he.1 (a₁ := ⟨a, k⟩) (a₂ := ⟨a, l⟩) h
  have off (M : Type) [AddCommGroup M] a b (x : κ a → M) k (h : b ≠ a) : Function.extend (e a) x 0 (e b k) = 0 :=
    Function.extend_apply' _ _ _ fun ⟨l, hl⟩ => h (congrArg Sigma.fst (he.1 (a₁ := ⟨a, l⟩) (a₂ := ⟨b, k⟩) hl)).symm
  refine ⟨fun a => .extend (e a), fun M _ => ⟨fun a x => by simp [(inj a).extend_apply], fun a b x h => ?_, fun x => ?_⟩⟩
  · ext; simp [off, h]
  · have := Fintype.ofFinite α
    ext i; obtain ⟨⟨a, k⟩, rfl⟩ := he.2 i
    rw [finsum_eq_sum_of_fintype, Finset.sum_apply, Finset.sum_eq_single a (fun b _ h => by simp [off, h.symm]) (by simp)]
    simp [(inj a).extend_apply]

end Lin.Sub
end GaussianFoundations
