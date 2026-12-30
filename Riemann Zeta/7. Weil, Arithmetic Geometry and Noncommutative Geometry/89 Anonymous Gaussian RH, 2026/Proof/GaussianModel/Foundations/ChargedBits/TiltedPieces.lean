-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.ChargedBits.ApproximateActions
import GaussianModel.Foundations.ChargedBits.Tilt

noncomputable section
namespace GaussianFoundations.TestsBoundedBy
open Lin.Sub Equiv
variable {Γ : Rules} {ω : Approx Γ} {ι κ α : Type} [Finite ι] [Finite κ] [Finite α] {t : Tilt Γ.𝒟 ω.L α}

/-- `{ t with Z b := move e (t.Z b) }`, as used in `TestsBoundedBy.Tilt.val_moved`, `TestsBoundedBy.Tilt.Max.moved`. -/
def Tilt.moved (t : Tilt Γ.𝒟 ω.L α) (e : Site ↪ Site) : Tilt Γ.𝒟 ω.L α := { t with Z b := move e (t.Z b) }

theorem Tilt.val_moved (e) {X : ω.L.Sub α} (h : Bd X) : (t.moved e).val (move e X) = t.val X := by
  simp only [val, moved, subDegree_move _ _ h, ← Hom.map_inf, Emb.rk_eq]

theorem Tilt.Max.moved {s X} (h : t.Max s X) (e) : (t.moved e).Max s (move e X) := by
  obtain ⟨S, c, o⟩ := exists_on_family t.Z
  obtain ⟨g, k⟩ := Site.exists_extend c e.injective.injOn
  refine ⟨bd_move _ h.1, fun Y y => ?_⟩
  obtain ⟨Y, b, rfl⟩ : ∃ Z, Bd Z ∧ perm g Z = Y := ⟨_, bd_perm g⁻¹ y, by simp⟩
  rw [val_moved _ h.1]
  simpa only [val, Tilt.moved, move_eq (o _) k, degreePerm _ _ b, ← Hom.map_inf, Emb.rk_eq] using h.2 Y b

namespace Cut.J
variable {c : Cut t} (j : c.J)

/-- Construction for tilted pieces used in `TestsBoundedBy.Cut.J.size_sub`, `TestsBoundedBy.Cut.J.degree_eq_tilted_sub_div`. -/
def sub : Subquot ω.L α := ⟨move odd j.bot, move odd j.top, by simpa only [lt_iff_le_not_ge, Emb.le_iff, top, bot] using j.2⟩

@[simp] theorem size_sub : j.sub.size = j.wt := by simp [Subquot.size, sub, wt]
theorem bd_top : Bd j.sub.top := bd_move _ j.max_top.1
theorem bd_bot : Bd j.sub.bot := bd_move _ j.max_bot.1
@[simp] theorem perm_top (g) : perm (spare g) j.sub.top = j.sub.top := perm_odd ..
@[simp] theorem perm_bot (g) : perm (spare g) j.sub.bot = j.sub.bot := perm_odd ..

theorem exists_perm (g) : ∃ π : Emb j.sub.lin j.sub.lin,
    ∀ {ι : Type} [Finite ι] (Y : j.sub.lin.Sub ι), j.sub.lift (π Y) = perm (spare g) (j.sub.lift Y) := by
  have {ι : Type} [Finite ι] (Y : j.sub.lin.Sub ι) : ∃ Z, j.sub.lift Z = perm (spare g) (j.sub.lift Y) :=
    ⟨_, j.sub.lift_induce_of_le (by simpa only [Lax.map_right, perm_bot] using (perm (spare g)).mono (j.sub.le_lift Y))
      (by simpa only [Lax.map_right, perm_top] using (perm (spare g)).mono (j.sub.lift_le Y))⟩
  choose F h using @this
  refine ⟨⟨.mk' F (fun X Y => j.sub.lift_inj.1 ?_) (fun f X => j.sub.lift_inj.1 ?_) fun f X => j.sub.lift_inj.1 ?_,
    fun X => (?_ : rk (F X) = _)⟩, h⟩
  all_goals simp [h, Subquot.lift_map, Subquot.lift_comap, Subquot.rk_eq]

instance : Sited j.sub.lin where
  perm g := (j.exists_perm g).choose
  perm_one X := j.sub.lift_inj.1 (by rw [(j.exists_perm _).choose_spec]; simp)
  perm_mul g h X := j.sub.lift_inj.1 (by
    rw [(j.exists_perm _).choose_spec, (j.exists_perm _).choose_spec, (j.exists_perm _).choose_spec, map_mul, perm_mul])
  exists_fixed X := by
    obtain ⟨S, c, o⟩ := exists_on (j.sub.lift X)
    refine ⟨_, c.preimage even.injective, fun g f => j.sub.lift_inj.1 (((j.exists_perm _).choose_spec _).trans (On.fixed o fun s m => ?_))⟩
    obtain ⟨s, rfl⟩ | ⟨s, rfl⟩ := even_or_odd s
    exacts [by simp [f s m], by simp]

theorem lift_perm (g) (Y : j.sub.lin.Sub ι) : j.sub.lift (perm g Y) = perm (spare g) (j.sub.lift Y) := (j.exists_perm g).choose_spec Y

instance : Deg Γ.𝒟 j.sub.lin where
  Bd :=
    { Mem Y := Bd (j.sub.lift Y)
      top := by intros; simpa using Bd.right j.bd_top
      inf h h' := by simpa using Bd.inf h h'
      map h := by simpa only [Subquot.lift_map] using Bd.sup (Bd.map h) (Bd.right j.bd_bot)
      comap h := by simpa only [Subquot.lift_comap] using Bd.inf (Bd.comap h) (Bd.right j.bd_top) }
  dg {ι} _ E Y := (((t.moved odd).right E).val (j.sub.lift Y) - ((t.moved odd).right E).val (j.sub.bot.right ι)) / j.wt - j.μ * rk Y
  degree_bot₂ := by simp
  degreeUnit := by
    rw [Subquot.lift_top, Tilt.val_right _ _ j.bd_top, Tilt.val_right _ _ j.bd_bot, rk_top]
    simp [sub, Tilt.val_moved _ j.max_top.1, Tilt.val_moved _ j.max_bot.1, μ]
  degree_fibre {ι κ _ _ f D E X Z} i h h' := by
    have : _ + ((t.moved odd).right E).val _ ≤ _ + ((t.moved odd).right E).val _ :=
      ((t.moved odd).right D).val_fibre (f := Subquot.mat α f) (E := ((t.moved odd).right E).D) (Z := ((t.moved odd).right E).Z)
        (fun p x z => by simpa using i p.1 _ fun k l => z (k, p.2) (add_le_add l le_rfl))
        (fun b x m => by simpa [Tilt.right] using fun k => fun_app_mem f (mem_right.1 m) k) h h'
    rw [Subquot.lift_inf, Subquot.lift_sup, Subquot.lift_map, Subquot.lift_comap, sup_assoc, sup_eq_right.2 (j.sub.le_lift Z),
      ← inf_assoc, inf_right_comm, inf_eq_left.2 (j.sub.lift_le X)]
    have p := j.wt_pos
    linear_combination this / j.wt + j.μ * rank_fibre f X Z
  degreeAdd {ι _} D E X h := by
    simp only [Tilt.val, Tilt.right, add_right_comm _ E]
    rw [degreeAdd _ E h, degreeAdd _ E (Bd.right j.bd_bot), j.sub.rk_lift, size_sub, rk_right]
    have := j.wt_pos; field_simp; ring
  degree_local {ι _} F D E U V X u v d h := by
    have k {X : ω.L.Sub (ι × α)} := degree_local (X := X) (fun p => F p.1 + (t.moved odd).D p.2) (fun p => u p.1) (fun p => v p.1) d
    simp only [Tilt.val, Tilt.right, add_assoc]
    linear_combination (k h - k (Bd.right j.bd_bot)) / j.wt

theorem bd_iff {Y : j.sub.lin.Sub ι} : Bd Y ↔ Bd (j.sub.lift Y) := .rfl

theorem degree_eq_tilted_sub_div (E) (Y : j.sub.lin.Sub ι) : dg E Y =
    (((t.moved odd).right E).val (j.sub.lift Y) - ((t.moved odd).right E).val (j.sub.bot.right ι)) / j.wt - j.μ * rk Y := rfl

instance : Symmetric j.sub.lin where
  bd_perm g _ h := by rw [bd_iff, lift_perm]; exact bd_perm _ (j.bd_iff.1 h)
  degreePerm g E Y h := by
    have e b : perm (spare g) (j.sub.lift Y) ⊓ ((t.moved odd).right E).Z b = perm (spare g) (j.sub.lift Y ⊓ ((t.moved odd).right E).Z b) := by
      simp [Tilt.right, Tilt.moved]
    simp only [degree_eq_tilted_sub_div, lift_perm, Tilt.val, degreePerm _ _ (j.bd_iff.1 h), e, Emb.rk_eq]

theorem bd_induce {U : ω.L.Sub (ι × α)} (h : Bd U) : Bd (j.sub.induce U) := by
  have := j.bd_top; have := j.bd_bot
  rw [bd_iff, Subquot.lift_induce]; in_class

/-- `j.sub.lax.comp (move even).toLax`, as used in `TestsBoundedBy.Cut.J.bd_down`, `TestsBoundedBy.Cut.J.on_down`. -/
def down : Lax ω.L j.sub.lin := j.sub.lax.comp (move even).toLax

theorem down_apply (X : ω.L.Sub ι) : j.down X = j.sub.induce ((move even X).left α) := rfl
theorem bd_down {X : ω.L.Sub ι} (h : Bd X) : Bd (j.down X) := j.bd_induce (Bd.left (bd_move _ h))

theorem down_perm (g) (X : ω.L.Sub ι) : j.down (perm g X) = perm g (j.down X) :=
  j.sub.lift_inj.1 (by simp [lift_perm, down_apply, Subquot.lift_induce])

theorem on_down {S} {X : ω.L.Sub ι} (o : On S X) : On S (j.down X) :=
  o.imp fun _ h => ⟨h.1, h.2.1, fun g f => by rw [← down_perm, h.2.2 g f]⟩

theorem sends_down (g a) {X Y : j.sub.lin.Sub ι} (h : Sends (move even (perm g (ω.graph a))) (j.sub.lift X) (j.sub.lift Y)) :
    Sends (perm g (j.down (ω.graph a))) X Y := by
  have k (a) (Z : ω.L.Sub α) : Sends (move even (perm g (ω.graph a))) (move odd Z) (move odd Z) := by
    simpa using (ω.keeps_odd a Z).hom (perm (spare g)).toHom
  rw [← down_perm]
  exact (((ω.rep.hom (perm g).toHom).hom (move even).toHom).subquot j.sub (k · _) (k · _)).2 a X Y h

/-- Construction for tilted pieces used in `TestsBoundedBy.Cut.J.good`, `TestsBoundedBy.Cut.sum_fine`. -/
abbrev piece : Approx Γ where
  L := j.sub.lin
  graph a := j.down (ω.graph a)
  rep := ((ω.rep.hom (move even).toHom).subquot j.sub (ω.keeps_odd · _) (ω.keeps_odd · _)).1
  bd_graph a := j.bd_down (ω.bd_graph a)
  on_graph h := j.on_down (ω.on_graph h)
  far X I a h := by
    obtain ⟨S, c, o⟩ := exists_on (j.sub.lift X)
    obtain ⟨k, e⟩ := Site.exists_extend I.countable_toSet even.injective.injOn
    refine ⟨_, c.preimage even.injective, fun g d => j.sends_down g a ?_⟩
    rw [← perm_even, move_eq (ω.on_graph h) e, ← perm_mul]
    exact ω.keeps h o fun s m => by simpa [e s m] using d s m
  swaps s u X := by
    obtain ⟨S, c, o⟩ := exists_on (ω.graph (Γ.swap s u))
    obtain ⟨k, e⟩ := Site.exists_extend ((c.insert s).insert u) even.injective.injOn
    rw [← perm_one (j.down _)]; apply j.sends_down
    rw [perm_one, move_eq o (g := k) fun x m => e x (by simp [m]), lift_perm, spare_swap, ← e s (by simp), ← e u (by simp), swap_apply_apply]
    simpa only [perm_mul, perm_perm_inv] using (ω.swaps s u (perm k⁻¹ (j.sub.lift X))).hom (perm k).toHom

theorem err : Err j.sub.lin c.ε := Err.of_unit fun Y h => by
  let U := (j.sub.lift Y).comap (.pull Prod.snd)
  have e : j.sub.lift Y = U.right Unit := by ext; simp [U, Unique.forall_iff]
  have b : Bd U := Bd.comap (j.bd_iff.1 h)
  have r := j.sub.rk_lift Y
  rw [e] at r
  have m : (t.moved odd).Max (j.s + c.ε) j.sub.bot := j.max_bot.moved odd
  have x := m.2 U b
  rw [degree_eq_tilted_sub_div, e, Tilt.val_right _ _ b, Tilt.val_right _ _ j.bd_bot, sub_le_iff_le_add, div_le_iff₀ j.wt_pos]
  simp at r ⊢
  have := j.wt_pos; have := rk_nonneg Y
  linear_combination x + (j.s + c.ε) * r + j.wt * rk Y * j.le_μ

theorem rk_down (X : ω.L.Sub ι) : j.wt * (rk (j.down X) - rk X) = cov X j.top - cov X j.bot := by
  rw [mul_sub, down_apply, ← size_sub, j.sub.rk_induce, size_sub]; simp only [cov, tens, sub, wt]; ring

end J
variable (c : Cut t)

theorem sum_rk_induce (U : ω.L.Sub (ι × α)) : ∑ j : c.J, j.wt * rk (j.sub.induce U) = rk U := by
  simp only [← J.size_sub, Subquot.rk_induce]
  exact (c.telescope fun P => rk (U ⊓ (move odd P).right ι)).trans (by simp)

theorem sum_rk_down (X : ω.L.Sub ι) : ∑ j : c.J, j.wt * rk (j.down X) = Nat.card α * rk X := (c.sum_rk_induce _).trans (by simp)

theorem le_sum_induce (E : ι → Γ.𝒟.group) {U : ω.L.Sub (ι × α)} (h : Bd U) :
    ((t.moved odd).right E).val U ≤ ∑ j : c.J, j.wt * (dg E (j.sub.induce U) + j.μ * rk (j.sub.induce U)) := by
  have e := c.telescope fun P => ((t.moved odd).right E).val (U ⊓ (move odd P).right ι)
  simp only [Lax.map_top, Lax.map_bot, right_top, right_bot, inf_top_eq, inf_bot_eq, Tilt.val_bot, sub_zero] at e
  refine e.ge.trans (Finset.sum_le_sum fun j _ => ?_)
  have := ((t.moved odd).right E).val_super (Bd.inf h (Bd.right j.bd_top)) (Bd.right j.bd_bot)
  rw [inf_assoc U, inf_eq_right.2 (j.sub.bot_le_top (ι := ι))] at this
  rw [j.degree_eq_tilted_sub_div E (j.sub.induce U), sub_add_cancel, mul_div_cancel₀ _ j.wt_pos.ne', Subquot.lift_induce]
  rw [show move odd j.top = j.sub.top from rfl, show move odd j.bot = j.sub.bot from rfl, sub_le_sub_iff]
  exact this.trans_eq (add_comm ..)

theorem le_sum_down (E : ι → Γ.𝒟.group) {X : ω.L.Sub ι} (h : Bd X) : Nat.card α * dg E X + t.a * ∑ b, cov X (t.Z b) ≤
    ∑ j : c.J, j.wt * (dg E (j.down X) + j.μ * (rk (j.down X) - rk X)) := by
  have a := c.le_sum_induce E (Bd.left (bd_move even h))
  have b : (t.moved odd).val ⊤ = t.val ⊤ := by simpa using t.val_moved odd Bd.top
  rw [Tilt.val_left _ _ (bd_move _ h), subDegree_move _ _ h, b] at a
  simp only [Tilt.moved, Emb.rk_eq, ← J.down_apply] at a
  simp only [mul_sub, ← add_sub_assoc, ← mul_assoc _ _ (rk X), Finset.sum_sub_distrib, ← Finset.sum_mul, c.sum_μ]
  simp only [cov]; linarith

end Cut
end GaussianFoundations.TestsBoundedBy
