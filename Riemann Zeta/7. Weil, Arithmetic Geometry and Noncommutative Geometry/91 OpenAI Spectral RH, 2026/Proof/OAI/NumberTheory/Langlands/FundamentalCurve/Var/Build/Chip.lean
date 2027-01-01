-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.System


/-!
# Chips
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
open ArithmeticIntersections
open scoped Ac
open Filter Topology
open scoped Analysis.Langlands.Frobenius MatrixVolume.BlockNorm

variable {R : Arith}
open VTape
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Arith.Compatible R] {t : VTape R G}
variable {T : System t}

section
variable {α β γ Z : Type*} [Zero Z]

/-- Sparse extension. -/
def plug (f : α ↪ β) (x : α → Z) : β → Z := Function.extend f x 0

@[simp] lemma plug_at (f : α ↪ β) (x : α → Z) (a) :
    plug f x (f a) = x a :=
  f.injective.extend_apply ..

lemma plug_off {f : α ↪ β} (x : α → Z) {b} (h : b ∉ Set.range f) :
    plug f x b = 0 :=
  Function.extend_apply' x (0 : β → Z) _ h

lemma sum_plug {A : Type*} [AddCommMonoid A] [Fintype α] [Fintype β]
    (f : α ↪ β) (x : α → Z) (v : Z → A) (h : v 0 = 0) :
    ∑ b, v (plug f x b) = ∑ a, v (x a) := by
  symm
  exact Fintype.sum_of_injective f f.injective _ _
    (fun _ n ↦ by rw [plug_off x n, h]) (fun _ ↦ by rw [plug_at])

@[simp] lemma plug_refl (x : α → Z) : plug (.refl _) x = x :=
  funext fun _ ↦ plug_at (.refl _) x _

lemma plug_trans (f : α ↪ β) (g : β ↪ γ) (x : α → Z) :
    plug (f.trans g) x = plug g (plug f x) := by
  funext c
  by_cases h : c ∈ Set.range g
  · obtain ⟨b,rfl⟩ := h
    rw [plug_at]
    by_cases h : b ∈ Set.range f
    · obtain ⟨a,rfl⟩ := h
      rw [plug_at]
      exact plug_at _ _ a
    rw [plug_off x h, plug_off]
    rintro ⟨a,r⟩; exact h ⟨a,g.injective r⟩
  rw [plug_off _ h, plug_off]
  rintro ⟨a,r⟩; exact h ⟨_,r⟩

end

/-- Data of a frame pin. Base effective width k (before any overlay cables).
Pin exit pays [0,v] if face = some v, otherwise whole. Active pins shave
δ of base width to ensure exact comparison after peeling. -/
structure Chip (T : System t) (α : Type) [Fintype α] : Type where
  /-- Field of `Chip` with type `Bool`. See `FundamentalCurve.Var.Build.Chip.place_at`, `FundamentalCurve.Var.Build.Chip.full_many`. -/
  many : Bool
  /-- Field of `Chip` with type `ℝ`. See `FundamentalCurve.Var.Build.mint_side`, `FundamentalCurve.Var.Build.Coin.single`. -/
  k : ℝ
  unit : many = true → k = 1
  /-- Field of `Chip` with type `α → Ray T many`. See `FundamentalCurve.Var.Build.Chip.place_at`, `FundamentalCurve.Var.Build.Chip.place_off`. -/
  ray : α → Ray T many
  /-- Field of `Chip` with type `Option ℝ`. See `FundamentalCurve.Var.Build.Chip.full_many`, `FundamentalCurve.Var.Build.Chip.full_single`. -/
  face : Option ℝ
  over v : face = some v → 0 ≤ v ∧ k ≤ v
  /-- Field of `Chip` with type `Tick → ℝ`. See `FundamentalCurve.Var.Build.Chip.insured`, `FundamentalCurve.Var.Build.Chip.full_single`. -/
  w : Tick → ℝ
  pos (i) : 0 < w i
  raw : ∀ᶠ i in later, w i =
    k + (∑ j, (ray j).cost i) - (if face.isSome then i.δ else 0)
  /-- Field of `Chip` with type `Tick → ℝ`. See `FundamentalCurve.Var.Build.Chip.create`, `FundamentalCurve.Var.Build.tender`. -/
  amp : Tick → ℝ
  /-- Field of `Chip` with type `ℝ`. See `FundamentalCurve.Var.Build.Chip.full_many`, `FundamentalCurve.Var.Build.Chip.yield_many`. -/
  bonus : ℝ
  limit : Tendsto amp later (𝓝 bonus)

variable {α β : Type} [Fintype α] [Fintype β]

namespace Chip

variable (x : Chip T α)

/-- In chip, `cost` denotes `∑ j, (x.ray j).cost i`. See `FundamentalCurve.Var.Build.Chip.cost_nn`, `FundamentalCurve.Var.Build.Chip.insured`. -/
def cost (i : Tick) := ∑ j, (x.ray j).cost i

lemma cost_nn (i) : 0 ≤ x.cost i := Finset.sum_nonneg fun _ _ ↦ Ray.cost_nn ..

/-- In chip, `full` denotes `x.face.map (fun v ↦ (0,v))`. See `FundamentalCurve.Var.Build.Chip.insured`, `FundamentalCurve.Var.Build.Chip.layout`. -/
def full : Band := x.face.map (fun v ↦ (0,v))

/-- In chip, `layout` denotes `⟨spread x.many i, x.w i, x.amp i, x.full⟩`. See `FundamentalCurve.Var.Build.Chip.create`, `FundamentalCurve.Var.Build.Chip.full_many`. -/
def layout (i : Tick) : Layout := ⟨spread x.many i, x.w i, x.amp i, x.full⟩

lemma insured :
    ∀ᶠ i in later, ∃ r ≤ x.cost i, (T.d i).Cuts (x.w i) x.full r := by
  filter_upwards [x.raw] with i h
  cases e : x.face with
  | none =>
    exact ⟨_, le_rfl, Or.inl (by rw [full, e]; exact (T.d i).void _)⟩
  | some v =>
    obtain ⟨v0,l⟩ := x.over v e
    obtain ⟨r,s,c⟩ := ((T.deal i).at_ (x.pos i) le_rfl v0 (.inl rfl)).shave
    simp [e] at h
    refine ⟨r, ?_, by rw [full, e]; exact c⟩
    unfold cost; linarith

/-- Construction for chip used in `FundamentalCurve.Var.Build.Chip.place_at`, `FundamentalCurve.Var.Build.Chip.arm_place`. -/
@[instance_reducible]
def place (f : α ↪ β) : Chip T β :=
  {x with
    ray := plug f x.ray
    raw := by
      filter_upwards [x.raw] with i h
      rw [sum_plug f x.ray (fun r ↦ r.cost i) (Ray.cost_zero i)]
      exact h
  }

lemma cost_place (f : α ↪ β) : (x.place f).cost = x.cost :=
  funext fun i ↦ sum_plug f x.ray (fun r ↦ r.cost i) (Ray.cost_zero i)

@[simp] lemma place_at (f : α ↪ β) (j) :
    (x.place f).ray (f j) = x.ray j := plug_at ..

lemma place_off {f : α ↪ β} {j} (h : j ∉ Set.range f) :
    (x.place f).ray j = 0 := plug_off _ h

end Chip
end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
