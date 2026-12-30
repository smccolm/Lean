-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Categories.FirstLimit.DirectSums

noncomputable section
namespace GaussianFoundations.Cat.LimitCategory
open CategoryTheory Limits MonoidalCategory Filter Topology Function Statement Bridge
variable {C : ℕ → Type} [∀ n, SmallCategory (C n)] [∀ n, Abelian (C n)] [∀ n, MonoidalCategory (C n)] [∀ n, SymmetricCategory (C n)]
  [∀ n, Numbers (C n)] [∀ n, Statement.Rules (C n)] {ξ : ℕ → ℝ} (Λ : LimitCategory C ξ) {E F F' : TameSeq C ξ} {κ ν : Type} [Finite κ] [Finite ν]

theorem tendsto_rank_im_hyperfilter (f : κ → (E ⟶ F)) :
    Tendsto (fun n => rnk (im fun i => (f i).hom n)) (hyperfilter ℕ) (𝓝 (rnk (im fun i => Λ.lim.map (f i)))) := by
  have key {D : Type} [SmallCategory D] [Abelian D] [MonoidalCategory D] [SymmetricCategory D] [Numbers D] [Statement.Rules D]
      (Φ : TameSeq C ξ ⥤ D) [Φ.Additive] : rank (subobjectImage (Φ.map (biproduct.lift f)) ⊤ : D) = rnk (im fun i => Φ.map (f i)) := by
    rw [((isQuot_coe _).along (ev_map_sum (κ := κ) Φ F).1).size rank, img_top, ofSubobject_imageSubobject, ← im_zero (A := Φ.obj F), along_im, along_im]
    simp [← Φ.map_comp]
  exact key Λ.lim ▸ (Λ.tendsto_rank (biproduct.lift f)).congr fun n => key (term n)

theorem ev_injective {f : κ → (E ⟶ F)} (h : ∀ n, Injective (ev fun i => (f i).hom n)) : Injective (ev fun i => Λ.lim.map (f i)) := by
  have r := tendsto_nhds_unique ((Λ.tendsto_rank_im_hyperfilter f).congr fun n => size_im _ (h n)) (Λ.tendsto_rank_obj E)
  exact (injective_iff_map_eq_zero _).2 fun a e => mem_bot.1 <|
    Λ.bundle E (back (fun i => Λ.lim.map (f i)) ⊥) (by simp [size_back rank, r]) ▸ mem_back.2 e

theorem exists_fraction (φ : Λ.lim.obj E ⟶ Λ.lim.obj F) : ∃ (G : _) (p : G ⟶ E) (q : G ⟶ F), IsIso (Λ.lim.map p) ∧ Λ.lim.map p ≫ φ = Λ.lim.map q := by
  obtain ⟨G, _, f, g, s, e⟩ := Λ.recover (subbundle_iff.2 ((sat_bot (Λ.bundle F) ⊤).back fun _ : Unit => Λ.lim.map biprod.fst ≫ φ + Λ.lim.map (-biprod.snd)))
  have := (Λ.exact f g s).mono
  have n {A B : Λ.D} (u : A ⟶ B) a : el (-u) a = -el u a := eq_neg_of_add_eq_zero_left (by rw [← elementMap_add]; simp)
  have m a : (∃ b, el (Λ.lim.map f) b = a) ↔ el φ (el (Λ.lim.map biprod.fst) a) = el (Λ.lim.map biprod.snd) a := by
    simpa [funext_iff, n, add_neg_eq_zero] using Iff.of_eq (congrArg (a ∈ elems ·) e)
  have c {E F G} (f : E ⟶ F) (g : F ⟶ G) a : el (Λ.lim.map g) (el (Λ.lim.map f) a) = el (Λ.lim.map (f ≫ g)) a := by simp
  have : Mono (Λ.lim.map (f ≫ biprod.fst)) := mono_iff.2 <| (injective_iff_map_eq_zero _).2 fun a h => by
    rw [← c] at h
    simpa [h, ← (m _).1 ⟨a, rfl⟩, -biprod.total] using congrArg (fun u => el (Λ.lim.map u) (el (Λ.lim.map f) a)) biprod.total.symm
  have : Epi (Λ.lim.map (f ≫ biprod.fst)) := epi_iff.2 fun a =>
    ((m (el (Λ.lim.map biprod.inl) a + el (Λ.lim.map biprod.inr) (el φ a))).2 (by simp [c, -Functor.map_comp])).imp fun b h => by
      rw [← c, h]; simp [c, -Functor.map_comp]
  exact ⟨G, f ≫ biprod.fst, f ≫ biprod.snd, isIso_of_mono_of_epi _, elementMap_ext fun a => by simpa using (m _).1 ⟨a, rfl⟩⟩

theorem exists_maps (Y : SumSubobject (Λ.lim.obj F) κ) : ∃ (E : _) (f : κ → (E ⟶ F)), Injective (ev fun i => Λ.lim.map (f i)) ∧ (im fun i => Λ.lim.map (f i)) = Y := by
  obtain ⟨M, φ, i, rfl⟩ := exists_im Y
  obtain ⟨E, ⟨e⟩⟩ := Λ.exists_iso (bundle_of_inj (Λ.bundle F) i)
  obtain ⟨u, hu⟩ := exists_lift (g := φ) (ev_map_sum Λ.lim F).1 fun x _ => (ev_map_sum Λ.lim F).2 x
  obtain ⟨G, p, q, _, h⟩ := Λ.exists_fraction (e.hom ≫ u)
  have k i : Λ.lim.map (q ≫ biproduct.π _ i) = (Λ.lim.map p ≫ e.hom) ≫ φ i := by simp [← h, ← hu]
  exact ⟨G, _, funext k ▸ ev_comp_inj _ i, im_eq_im _ k⟩

theorem exists_map (Y : Subobject (Λ.lim.obj F)) : ∃ (E : _) (f : E ⟶ F), Mono (Λ.lim.map f) ∧ subobjectImage (Λ.lim.map f) ⊤ = Y :=
  let ⟨E, f, i, e⟩ := Λ.exists_maps (auxiliaryTransform Y)
  ⟨E, f (), mono_iff.2 fun _ _ h => i (funext fun _ => h), auxiliaryTransform.injective (by rwa [img_top, ofSubobject_imageSubobject])⟩

/-- Predicate for limit operations used in `Cat.LimitCategory.to_iff`, `Cat.LimitCategory.sumTo_im`. -/
def SumTo (X : ∀ n, SumSubobject (F.obj n) κ) (Y : SumSubobject (Λ.lim.obj F) κ) : Prop := ∃ (E : _) (f : κ → (E ⟶ F)),
  (im fun i => Λ.lim.map (f i)) = Y ∧ Tendsto (fun n => dist (im fun i => (f i).hom n) (X n)) (hyperfilter ℕ) (𝓝 0)

theorem sumTo_im (f : κ → (E ⟶ F)) : Λ.SumTo (fun n => im fun i => (f i).hom n) (im fun i => Λ.lim.map (f i)) := ⟨E, f, rfl, by simp⟩

theorem exists_sumTo (Y : SumSubobject (Λ.lim.obj F) κ) : ∃ X, Λ.SumTo X Y := let ⟨_, f, _, e⟩ := Λ.exists_maps Y; ⟨_, e ▸ Λ.sumTo_im f⟩

theorem sumTo_bot : Λ.SumTo (F := F) (κ := κ) (fun _ => ⊥) ⊥ := by simpa using Λ.sumTo_im fun _ : κ => (0 : F ⟶ F)

theorem _root_.GaussianFoundations.Cat.im_sum {D : Type} [SmallCategory D] [Abelian D] (Φ : TameSeq C ξ ⥤ D) [Φ.Additive] :
    (im fun i => Φ.map (biproduct.π (fun _ : κ => F) i)) = ⊤ := top_le_iff.1 fun x _ => (ev_map_sum Φ F).2 x

theorem sumTo_top : Λ.SumTo (F := F) (κ := κ) (fun _ => ⊤) ⊤ :=
  ⟨_, _, im_sum Λ.lim, tendsto_const_nhds.congr fun n => (dist_self ⊤).symm.trans (congrArg (dist · _) (im_sum (term n)).symm)⟩

variable {Λ}

theorem to_iff {X : ∀ n, Subobject (F.obj n)} {Y} : Λ.HasSubobjectLimit X Y ↔ Λ.SumTo (fun n => auxiliaryTransform (X n)) (auxiliaryTransform Y) := by
  simp only [HasSubobjectLimit, ← auxiliaryTransform.injective.eq_iff (b := Y), distance_dist, img_top, ofSubobject_imageSubobject]
  exact exists_congr fun E => ⟨fun ⟨f, h⟩ => ⟨fun _ => f, h⟩, fun ⟨f, h⟩ => ⟨f (), h⟩⟩

namespace SumTo
variable {X X' : ∀ n, SumSubobject (F.obj n) κ} {Y Y' : SumSubobject (Λ.lim.obj F) κ}

theorem congr_dist (h : Λ.SumTo X Y) (d : Tendsto (fun n => dist (X n) (X' n)) (hyperfilter ℕ) (𝓝 0)) : Λ.SumTo X' Y :=
  let ⟨E, f, e, t⟩ := h; ⟨E, f, e, squeeze_zero (fun _ => dist_nonneg) (fun n => dist_triangle _ (X n) _) (by simpa using t.add d)⟩

theorem congr (h : Λ.SumTo X Y) (e : ∀ᶠ n in hyperfilter ℕ, X n = X' n) : Λ.SumTo X' Y :=
  h.congr_dist (tendsto_const_nhds.congr' (e.mono fun n e => by simp [e]))

theorem tendsto_rank_of_sumTo (h : Λ.SumTo X Y) : Tendsto (fun n => rnk (X n)) (hyperfilter ℕ) (𝓝 (rnk Y)) := by
  obtain ⟨E, f, rfl, t⟩ := h
  exact (Λ.tendsto_rank_im_hyperfilter f).congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun _ => abs_rank_sub_le_dist ..) t)

theorem tendsto_excess (h : Λ.SumTo X Y) (k : Λ.SumTo X' Y') : Tendsto (fun n => excess (X n) (X' n)) (hyperfilter ℕ) (𝓝 (excess Y Y')) := by
  obtain ⟨⟨E, f, rfl, s⟩, G, g, rfl, t⟩ := And.intro h k
  refine .congr_dist ?_ (squeeze_zero (fun _ => dist_nonneg) (fun _ => dist_excess_le ..) (add_zero (0 : ℝ) ▸ s.add t :))
  rw [excess, sup_map]
  exact ((Λ.tendsto_rank_im_hyperfilter _).sub (Λ.tendsto_rank_im_hyperfilter g)).congr fun n => congrArg (rnk · - _) (sup_map (term n) f g).symm

theorem tendsto_dist (h : Λ.SumTo X Y) (k : Λ.SumTo X' Y') : Tendsto (fun n => dist (X n) (X' n)) (hyperfilter ℕ) (𝓝 (dist Y Y')) :=
  (h.tendsto_excess k).add (k.tendsto_excess h)

theorem of_dist (h : Λ.SumTo X Y) (d : dist Y Y' = 0) : Λ.SumTo X Y' :=
  let ⟨_, k⟩ := Λ.exists_sumTo Y'; k.congr_dist (d ▸ dist_comm Y Y' ▸ k.tendsto_dist h)

theorem dist_eq (h : Λ.SumTo X Y) (k : Λ.SumTo X Y') : dist Y Y' = 0 := tendsto_nhds_unique (h.tendsto_dist k) (by simp)

theorem unique (h : Λ.SumTo X Y) (k : Λ.SumTo X Y') (s : Sat Y ⊤) (t : Sat Y' ⊤) : Y = Y' := s.eq_of_dist t (h.dist_eq k)

theorem le (h : Λ.SumTo X Y) (k : Λ.SumTo X' Y') (s : Sat Y' ⊤) (l : ∀ᶠ n in hyperfilter ℕ, X n ≤ X' n) : Y ≤ Y' :=
  s.le_of_excess (le_of_tendsto (h.tendsto_excess k) (l.mono fun _ l => (excess_of_le l).le))

theorem sumTo_of_tendsto_excess_rank (h : Λ.SumTo X Y) (e : Tendsto (fun n => excess (X n) (X' n)) (hyperfilter ℕ) (𝓝 0))
    (r : Tendsto (fun n => rnk (X' n)) (hyperfilter ℕ) (𝓝 (rnk Y))) : Λ.SumTo X' Y :=
  h.congr_dist (by simpa [dist_two] using ((e.const_mul 2).add r).sub h.tendsto_rank_of_sumTo)

theorem of_excess (h : ∀ E (f : κ → (E ⟶ F)), Tendsto (fun n => excess (im fun i => (f i).hom n) (X n)) (hyperfilter ℕ)
    (𝓝 (excess (im fun i => Λ.lim.map (f i)) Y))) : Λ.SumTo X Y := by
  obtain ⟨E, f, -, rfl⟩ := Λ.exists_maps Y
  refine (Λ.sumTo_im f).sumTo_of_tendsto_excess_rank (by simpa using h E f) ?_
  have e n : (im fun i => (biproduct.π (fun _ : κ => F) i).hom n) = ⊤ := im_sum (term n)
  simpa only [e, im_sum, excess_of_ge le_top, sub_sub_cancel] using (Λ.sumTo_top (F := F) (κ := κ)).tendsto_rank_of_sumTo.sub (h _ (biproduct.π fun _ => F))

theorem sup (h : Λ.SumTo X Y) (k : Λ.SumTo X' Y') : Λ.SumTo (fun n => X n ⊔ X' n) (Y ⊔ Y') := by
  obtain ⟨⟨E, f, rfl, s⟩, G, g, rfl, t⟩ := And.intro h k
  exact ⟨_, _, (sup_map Λ.lim f g).symm, squeeze_zero (fun _ => dist_nonneg)
    (fun n => (congrArg (dist · _) (sup_map (term n) f g)).ge.trans (dist_sup ..)) (add_zero (0 : ℝ) ▸ s.add t :)⟩

theorem inf (h : Λ.SumTo X Y) (k : Λ.SumTo X' Y') : Λ.SumTo (fun n => X n ⊓ X' n) (Y ⊓ Y') := by
  obtain ⟨Z, z⟩ := Λ.exists_sumTo (Y ⊓ Y')
  refine z.sumTo_of_tendsto_excess_rank (squeeze_zero (fun _ => excess_nonneg ..) (fun _ => excess_inf ..) ?_) ?_
  · simpa [excess_of_le] using (z.tendsto_excess h).add (z.tendsto_excess k)
  · simpa [excess_eq] using h.tendsto_rank_of_sumTo.sub (h.tendsto_excess k)

theorem map (h : Λ.SumTo X Y) (m : Mat κ ν) : Λ.SumTo (fun n => (X n).map m) (Y.map m) := by
  obtain ⟨E, f, rfl, t⟩ := h
  refine ⟨E, m.app f, by simp [map_im, map_app], squeeze_zero (fun _ => dist_nonneg) (fun n => .trans (le_of_eq ?_) (dist_map m ..)) t⟩
  rw [map_im]; congr 2; exact funext (map_app (term n) m f)

theorem comap (h : Λ.SumTo X Y) (m : Mat ν κ) : Λ.SumTo (fun n => (X n).comap m) (Y.comap m) := .of_excess fun E f => by
  have e n i : (m.app f i).hom n = m.app (fun i => (f i).hom n) i := map_app (term n) m f i
  convert (Λ.sumTo_im (m.app f)).tendsto_excess h using 2 <;> exact excess_congr (by simp [map_app, e])

theorem reindex (h : Λ.SumTo X Y) (e : κ ≃ ν) : Λ.SumTo (fun n => (X n).reindex e) (Y.reindex e) := h.comap _

theorem prod {X' : ∀ n, SumSubobject (F.obj n) ν} {Y'} (h : Λ.SumTo X Y) (k : Λ.SumTo X' Y') : Λ.SumTo (fun n => (X n).prod (X' n)) (Y.prod Y') :=
  (h.comap _).inf (k.comap _)

theorem push (h : Λ.SumTo X Y) (u : F ⟶ F') : Λ.SumTo (fun n => push (u.hom n) (X n)) (push (Λ.lim.map u) Y) := by
  obtain ⟨E, f, rfl, t⟩ := h
  exact ⟨E, fun i => f i ≫ u, by simp, squeeze_zero (fun _ => dist_nonneg) (fun n => .trans (by simp) (dist_push (u.hom n) ..)) t⟩

theorem along {X : ∀ n, SumSubobject (F.obj n) Unit} {Y} (h : Λ.SumTo X Y) (u : κ → (F ⟶ F')) :
    Λ.SumTo (fun n => along (fun i => (u i).hom n) (X n)) (along (fun i => Λ.lim.map (u i)) Y) := by
  obtain ⟨E, f, rfl, t⟩ := h
  obtain ⟨f, rfl⟩ : ∃ g, (fun _ => g) = f := ⟨f (), rfl⟩
  exact ⟨E, fun i => f ≫ u i, by simp [along_im],
    squeeze_zero (fun _ => dist_nonneg) (fun n => .trans (by simp [along_im]) (dist_along (fun i => (u i).hom n) ..)) t⟩

theorem back (h : Λ.SumTo X Y) (u : κ → (F' ⟶ F)) : Λ.HasSubobjectLimit (fun n => back (fun i => (u i).hom n) (X n)) (back (fun i => Λ.lim.map (u i)) Y) :=
  to_iff.2 <| .of_excess fun E f => by
    convert (Λ.sumTo_im fun i => f () ≫ u i).tendsto_excess h using 2 <;> exact excess_congr (by simp [mem_ofSubobject_iff])

theorem tensor {X' : ∀ n, SumSubobject (F'.obj n) ν} {Y'} (h : Λ.SumTo X Y) (k : Λ.SumTo X' Y') :
    Λ.SumTo (F := F ⊗ F') (fun n => X n ⊠ X' n) (Bridge.push (Functor.LaxMonoidal.μ Λ.lim F F') (Y ⊠ Y')) := by
  obtain ⟨⟨E, f, -, rfl⟩, G, g, -, rfl⟩ := And.intro (Λ.exists_maps Y) (Λ.exists_maps Y')
  have t : Λ.SumTo (F := F ⊗ F') (fun n => (im fun i => (f i).hom n) ⊠ im fun i => (g i).hom n)
      (Bridge.push (Functor.LaxMonoidal.μ Λ.lim F F') ((im fun i => Λ.lim.map (f i)) ⊠ im fun i => Λ.lim.map (g i))) := by
    simp only [im_tensor, push_im]
    rw [im_eq_im (Functor.LaxMonoidal.μ Λ.lim E G) fun _ => Functor.LaxMonoidal.μ_natural ..]; exact Λ.sumTo_im fun p : κ × ν => f p.1 ⊗ₘ g p.2
  refine t.sumTo_of_tendsto_excess_rank (squeeze_zero (fun _ => excess_nonneg ..) (fun n => excess_tensor (F.2.1 n) (F'.2.1 n) ..) ?_) ?_
  · simpa using (((Λ.sumTo_im f).tendsto_excess h).mul (Λ.tendsto_rank_im_hyperfilter g)).add ((Λ.tendsto_rank_im_hyperfilter f).mul ((Λ.sumTo_im g).tendsto_excess k))
  · rw [size_push, subobjectRank_tensor (Λ.bundle _) (Λ.bundle _)]
    exact (h.tendsto_rank_of_sumTo.mul k.tendsto_rank_of_sumTo).congr fun n => (subobjectRank_tensor (F.2.1 n) (F'.2.1 n)).symm

end SumTo

namespace HasSubobjectLimit
variable {X X' : ∀ n, Subobject (F.obj n)} {Y Y' : Subobject (Λ.lim.obj F)}

theorem sum (h : Λ.HasSubobjectLimit X Y) : Λ.SumTo (fun n => auxiliaryTransform (X n)) (auxiliaryTransform Y) := to_iff.1 h

theorem tendsto_rank (h : Λ.HasSubobjectLimit X Y) : Tendsto (fun n => rank (X n : C n)) (hyperfilter ℕ) (𝓝 (rank (Y : Λ.D))) := by
  simpa using h.sum.tendsto_rank_of_sumTo

theorem tendsto_distance (h : Λ.HasSubobjectLimit X Y) (k : Λ.HasSubobjectLimit X' Y') : Tendsto (fun n => distance (X n) (X' n)) (hyperfilter ℕ) (𝓝 (distance Y Y')) := by
  simpa only [distance_dist] using h.sum.tendsto_dist k.sum

theorem inf (h : Λ.HasSubobjectLimit X Y) (k : Λ.HasSubobjectLimit X' Y') : Λ.HasSubobjectLimit (fun n => X n ⊓ X' n) (Y ⊓ Y') := to_iff.2 (by simpa using h.sum.inf k.sum)
theorem sup (h : Λ.HasSubobjectLimit X Y) (k : Λ.HasSubobjectLimit X' Y') : Λ.HasSubobjectLimit (fun n => X n ⊔ X' n) (Y ⊔ Y') := to_iff.2 (by simpa using h.sum.sup k.sum)

theorem img (h : Λ.HasSubobjectLimit X Y) (u : F ⟶ F') : Λ.HasSubobjectLimit (fun n => subobjectImage (u.hom n) (X n)) (subobjectImage (Λ.lim.map u) Y) :=
  to_iff.2 (by simpa only [ofSubobject_img] using h.sum.push u)

theorem preimg (h : Λ.HasSubobjectLimit X Y) (u : F' ⟶ F) : Λ.HasSubobjectLimit (fun n => preimg (u.hom n) (X n)) (preimg (Λ.lim.map u) Y) := by
  convert h.sum.back fun _ => u <;> exact ext_elems (by simp [mem_ofSubobject_iff])

end HasSubobjectLimit
end GaussianFoundations.Cat.LimitCategory
