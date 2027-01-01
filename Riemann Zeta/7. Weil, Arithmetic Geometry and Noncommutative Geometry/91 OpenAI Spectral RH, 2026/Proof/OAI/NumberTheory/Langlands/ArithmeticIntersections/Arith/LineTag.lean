-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.LineMul

/-! Reframed line expressions -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {ι : Type} {C D : Ac.{0}} [Tensor C] [Tensor D]
    {F : TFun C D} {R : Arith}

/-- A tag naming a form over T in the generic category D. -/
structure LineTag (ι : Type) (F : TFun C D) (T : D) where
  /-- Field of `LineTag` with type `C`. See `ArithmeticIntersections.Arith.LineTag.bip`, `ArithmeticIntersections.Arith.LineTag.mul`. -/
  X : C
  /-- Field of `LineTag` with type `LineExpr ι X`. See `ArithmeticIntersections.Arith.LineTag.bip`, `ArithmeticIntersections.Arith.LineTag.mul`. -/
  expr : LineExpr ι X
  /-- Field of `LineTag` with type `IsoA (F X) T`. See `ArithmeticIntersections.Arith.LineTag.bip`, `ArithmeticIntersections.Arith.LineTag.mul`. -/
  iso : IsoA (F X) T

namespace LineTag

variable {P Q : D}

/-- In line tag, `ofExpr` denotes `⟨X,e,.refl _⟩`. See `ArithmeticIntersections.Arith.LineTag.eval_ofExpr`, `ArithmeticIntersections.Arith.LineTag.over_ofExpr`. -/
def ofExpr (F : TFun C D) {X : C} (e : LineExpr ι X) : LineTag ι F (F X) :=
  ⟨X,e,.refl _⟩

/-- In line tag, `bip` denotes `⟨_, p.expr.bip q.expr, F.bipFrame p.iso q.iso⟩`. See `ArithmeticIntersections.Arith.LineTag.eval_bip`, `ArithmeticIntersections.Arith.LineTag.over_bip`. -/
def bip (p : LineTag ι F P) (q : LineTag ι F Q) : LineTag ι F (Langlands.bip P Q) :=
  ⟨_, p.expr.bip q.expr, F.bipFrame p.iso q.iso⟩

/-- In line tag, `unit` denotes `⟨_, .wire _, F.unit.symm⟩`. See `ArithmeticIntersections.Arith.LineTag.eval_unit`, `ArithmeticIntersections.Arith.LineTag.over_unit`. -/
def unit : LineTag ι F (tUnit D) :=
  ⟨_, .wire _, F.unit.symm⟩

/-- In line tag, `line` denotes `⟨_, .shift i (.wire _), F.unit.symm⟩`. See `ArithmeticIntersections.Arith.LineTag.eval_line`, `ArithmeticIntersections.Arith.LineTag.over_line`. -/
def line (i : ι) : LineTag ι F (tUnit D) :=
  ⟨_, .shift i (.wire _), F.unit.symm⟩

/-- A normalization of the product of two expressions. -/
structure Product {X Y : C} (e : LineExpr ι X) (d : LineExpr ι Y) where
  /-- Field of `Product` with type `C`. See `ArithmeticIntersections.Arith.LineTag.mul`. -/
  Z : C
  /-- Field of `Product` with type `LineExpr ι Z`. See `ArithmeticIntersections.Arith.LineTag.mul`. -/
  expr : LineExpr ι Z
  /-- Field of `Product` with type `IsoA Z (X ⊗ₒ Y)`. See `ArithmeticIntersections.Arith.LineTag.mul`. -/
  iso : IsoA Z (X ⊗ₒ Y)
  eval : ∀ {R : Arith} (G : TFun C R.B) l,
    (expr.ev G l).reframe (G.wgen.iso iso) = G.wgen.pfMul (e.ev G l) (d.ev G l)

/-- Construction for line tag used in `ArithmeticIntersections.Arith.LineTag.mul`. -/
def product {X Y : C} (e : LineExpr ι X) (d : LineExpr ι Y) : Product e d :=
  Classical.choice (by obtain ⟨_,_,_,h⟩ := e.repMul d; exact ⟨⟨_, _, _, h⟩⟩)

/-- Construction for line tag used in `ArithmeticIntersections.Arith.LineTag.eval_mul`, `ArithmeticIntersections.Arith.LineTag.over_mul`. -/
def mul (p : LineTag ι F P) (q : LineTag ι F Q) : LineTag ι F (P ⊗ₒ Q) :=
  let w := product p.expr q.expr
  ⟨_, w.expr, (F.iso w.iso).trans (F.mulFrame p.iso q.iso)⟩

variable (G : TFun C R.B) (l : ι → R.UnitForm) {A B : R.G}
    (p : LineTag ι G.wgen A) (q : LineTag ι G.wgen B)

/-- In line tag, `eval` denotes `(p.expr.ev G l).reframe p.iso`. See `ArithmeticIntersections.Arith.LineTag.eval_bip`, `ArithmeticIntersections.Arith.LineTag.eval_mul`. -/
def eval (p : LineTag ι G.wgen A) : Form A :=
  (p.expr.ev G l).reframe p.iso

theorem eval_ofExpr {X : C} (e : LineExpr ι X) :
    eval G l (ofExpr _ e) = e.ev G l := Form.reframe_refl _

theorem eval_unit : eval G l unit = R.unit.form := by
  unfold eval unit
  rw [Form.reframe_eq_iff_reframe_symm, IsoA.symm_symm]
  exact (Reform.of G).unit

theorem eval_bip :
    (p.bip q).eval G l = (p.eval G l).bip (q.eval G l) :=
  TFun.InFrame.bip (F := G.wgen) rfl rfl

theorem eval_mul :
    (p.mul q).eval G l = (p.eval G l).tensor (q.eval G l) := by
  simp only [mul, eval, Form.reframe_trans, Product.eval]
  exact TFun.InFrame.mul (F := G.wgen) rfl rfl

theorem eval_line (i : ι) : eval G l (line i) = l i := by
  simp only [eval, line, LineExpr.ev_shift, Form.vadd_reframe]
  change l i +ᵥ eval G l unit = _
  rw [eval_unit]
  exact add_zero (l i)

end LineTag
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
