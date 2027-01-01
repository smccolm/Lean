-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.LMS.GradingDefs

/-!
# Relations compatible with LMS basic operations
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LMS
variable {C : Ac} [Tensor C] [Rows C] {ι : Type*} {b : Bool}

/-- Simultaneous families of points, satisfying closure under basic operations.
Use `F.has x`. -/
@[ext] structure Family (S : ι → LMS C b) where
  /-- Field of `Family` with type `(∀ i, (S i) A) → Prop`. See `LMS.Family.HasProj.of`, `LMS.Family.HasRest.of`. -/
  has {A} : (∀ i, (S i) A) → Prop
  zero (A) : has (fun i => (0 : S i A))
  act {A B} {x : ∀ i, S i A} : has x → ∀ e : A.Iso B, has (fun i => (S i).act e (x i))
  shift {A} {x : ∀ i, S i A} : has x → ∀ t, has (fun i => shift (x i) t)
  sum {A B} {x : ∀ i, S i A} {y : ∀ i, S i B} :
    has x → has y → ∀ h : A.Same B, has (fun i => (S i).sum h (x i) (y i))
  mul {A B} {x : ∀ i, S i A} {y : ∀ i, S i B} :
    has x → has y → has (fun i => (S i).mul (x i) (y i))

instance {S : ι → LMS C b} : LE (Family S) :=
  ⟨fun F G => ∀ ⦃A⦄ ⦃x : ∀ i, S i A⦄, F.has x → G.has x⟩

/-- Conditions for family with fields `sup`, `inf`. See `LMS.Family.hull_le`, `LMS.Family.hull_full`. -/
structure Family.Full {S : ι → LMS C b} (F : Family S) : Prop where
  sup {A} {x y : ∀ i, S i A} : F.has x → F.has y → F.has (x ⊔ y)
  inf {A} {x y : ∀ i, S i A} : F.has x → F.has y → F.has (x ⊓ y)
  proj {A B} (h : Row.Same A B) {x : ∀ i, S i h.sum} :
    F.has x → F.has (fun i => (S i).proj h (x i))
  rest {A B} (h : Row.Same A B) {x : ∀ i, S i h.sum} :
    F.has x → F.has (fun i => (S i).rest h (x i))

variable {b' : Bool}

/-- Data for family with fields including `has`, `zero`. See `LMS.Rel.le_hull`, `LMS.Rel.le_close`. -/
@[ext] structure Rel (S : LMS C b) (T : LMS C b') where
  /-- Field of `Rel` with type `S A → T A → Prop`. See `LMS.Rel.hull_normal_iff`, `LMS.Rel.closure_has_unary`. -/
  has {A} : S A → T A → Prop
  zero (A) : has (0 : S A) 0
  act {A B} {x : S A} {y : T A} :
    has x y → ∀ e : A.Iso B, has (S.act e x) (T.act e y)
  shift {A} {x : S A} {y : T A} :
    has x y → ∀ t, has (shift x t) (shift y t)
  sum {A B} {x : S A} {y : T A} {x' : S B} {y' : T B} :
    has x y → has x' y' → ∀ h : A.Same B, has (S.sum h x x') (T.sum h y y')
  mul {A B} {x : S A} {y : T A} {x' : S B} {y' : T B} :
    has x y → has x' y' → has (S.mul x x') (T.mul y y')

variable {S : LMS C b} {T : LMS C b'}

instance : LE (Rel S T) :=
  ⟨fun F G => ∀ ⦃A⦄ ⦃x : S A⦄ ⦃y : T A⦄, F.has x y → G.has x y⟩

/-- In family, `Isometric` denotes `∀ ⦃A⦄ ⦃x x' : S A⦄ ⦃y y' : T A⦄, F.has x y → F.has x' y' → dist x x' = dist y y'`. See `LMS.Rel.Isometric.hull`, `LMS.Rel.Isometric.close`. -/
def Rel.Isometric (F : Rel S T) : Prop :=
  ∀ ⦃A⦄ ⦃x x' : S A⦄ ⦃y y' : T A⦄, F.has x y → F.has x' y' → dist x x' = dist y y'

/-- Conditions for family with fields including `sup`, `inf`. See `LMS.Rel.Full.close`, `LMS.Rel.Isometric.extend`. -/
structure Rel.AllClosed (F : Rel S T) : Prop where
  sup {A} {x x' : S A} {y y' : T A} :
    F.has x y → F.has x' y' → F.has (x ⊔ x') (y ⊔ y')
  inf {A} {x x' : S A} {y y' : T A} :
    F.has x y → F.has x' y' → F.has (x ⊓ x') (y ⊓ y')
  proj {A B} (h : Row.Same A B) {x y} :
    F.has x y → F.has (S.proj h x) (T.proj h y)
  rest {A B} (h : Row.Same A B) {x y} :
    F.has x y → F.has (S.rest h x) (T.rest h y)
  closed (A) : IsClosed {p : S A × T A | F.has p.1 p.2}

/-- Data for family with fields including `has`, `zero`. See `LMS.span_le`, `LMS.span_mono`. -/
@[ext] structure Subsys (S : LMS C b) where
  /-- Field of `Subsys` with type `S A → Prop`. See `LMS.Subsys.top_has`, `LMS.Subsys.has_incl`. -/
  has {A} : S A → Prop
  zero (A) : has (0 : S A)
  act {A B} {x : S A} : has x → ∀ e : A.Iso B, has (S.act e x)
  shift {A} {x : S A} : has x → ∀ t, has (shift x t)
  sum {A B} {x : S A} {y : S B} : has x → has y → ∀ h : A.Same B, has (S.sum h x y)
  mul {A B} {x : S A} {y : S B} : has x → has y → has (S.mul x y)
  sup {A} {x y : S A} : has x → has y → has (x ⊔ y)
  inf {A} {x y : S A} : has x → has y → has (x ⊓ y)
  proj {A B} (h : Row.Same A B) {x} : has x → has (S.proj h x)
  rest {A B} (h : Row.Same A B) {x} : has x → has (S.rest h x)
  closed (A) : IsClosed {x : S A | has x}

instance : LE (Subsys S) :=
  ⟨fun F G => ∀ ⦃A⦄ ⦃x : S A⦄, F.has x → G.has x⟩

/-- In family, `Generates` denotes `∀ F : Subsys S, (∀ ⦃A⦄ ⦃x : S A⦄, P x → F.has x) → ∀ ⦃A⦄ (x : S A), F.has x`. See `LMS.generates_iff`, `LMS.span_generates`. -/
def Generates (S : LMS C b) (P : ∀ {A}, S A → Prop) : Prop :=
  ∀ F : Subsys S, (∀ ⦃A⦄ ⦃x : S A⦄, P x → F.has x) → ∀ ⦃A⦄ (x : S A), F.has x

/-- Data for family with fields including `toFun`, `dist_map`. See `LMS.Embedding.rk_map`, `LMS.Subsys.incl_lift`. -/
@[ext] structure Embedding (S : LMS C b) (T : LMS C b') where
  /-- Field of `Embedding` with type `S A → T A`. See `LMS.Embedding.rk_map`, `LMS.Embedding.dist_le`. -/
  toFun {A} : S A → T A
  dist_map {A} (x y : S A) : dist (toFun x) (toFun y) = dist x y
  map_zero (A) : toFun (0 : S A) = 0
  map_act {A B} (e : Row.Iso A B) (x : S A) : toFun (S.act e x) = T.act e (toFun x)
  map_shift {A} (x : S A) (t : ℝ) : toFun (shift x t) = shift (toFun x) t
  map_sum {A B} (h : Row.Same A B) (x : S A) (y : S B) :
    toFun (S.sum h x y) = T.sum h (toFun x) (toFun y)
  map_mul {A B} (x : S A) (y : S B) :
    toFun (S.mul x y) = T.mul (toFun x) (toFun y)

instance : CoeFun (Embedding S T) (fun _ => ∀ {A}, S A → T A) := ⟨Embedding.toFun⟩

end OAI.NumberTheory.Langlands.LMS
