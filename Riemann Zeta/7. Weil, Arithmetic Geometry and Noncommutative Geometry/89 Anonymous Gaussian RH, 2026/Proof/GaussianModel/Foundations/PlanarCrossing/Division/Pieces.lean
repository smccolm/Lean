-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.PlanarCrossing.Division.Ranks
import GaussianModel.Foundations.PlanarCrossing.Division.EdgeIncidenceWire

open Finset Classical

namespace GaussianFoundations.Seed.Division

lemma fld_succ (w y i : ℕ) : fld w y (i + 1) = fld w (y / 2 ^ w) i := by
  rw [fld, fld, Nat.div_div_eq_div_mul, ← pow_add, mul_add_one, add_comm]

lemma fld_ext {w n x y : ℕ} (hx : x < 2 ^ (w * n)) (hy : y < 2 ^ (w * n)) (h : ∀ i < n, fld w x i = fld w y i) : x = y := by
  induction n generalizing x y with
  | zero => simp at hx hy; omega
  | succ n ih =>
    rw [mul_add_one, add_comm, pow_add] at hx hy
    refine Nat.ext_div_mod (n := 2 ^ w) (ih (Nat.div_lt_of_lt_mul hx) (Nat.div_lt_of_lt_mul hy) fun i hi => ?_) ?_
    · simpa only [fld_succ] using h (i + 1) (by omega)
    · simpa [fld] using h 0 (by omega)

lemma exists_fld (w n : ℕ) (f : ℕ → ℕ) (h : ∀ i, f i < 2 ^ w) : ∃ y < 2 ^ (w * n), ∀ i < n, fld w y i = f i := by
  induction n generalizing f with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨y, hy, e⟩ := ih (f <| · + 1) fun _ => h _
    refine ⟨f 0 + y * 2 ^ w, by rw [mul_add_one, pow_add]; nlinarith [h 0], ?_⟩
    rintro (_ | i) hi
    · simp [fld, Nat.mod_eq_of_lt (h 0)]
    · rw [fld_succ, Nat.add_mul_div_right _ _ (Nat.two_pow_pos w), Nat.div_eq_of_lt (h 0), zero_add, e i (by omega)]

variable {L E : Type} {ports : ℕ → List (Port (L ⊕ E))} {ls : List L} {γ : ℕ} {p : Par} {Γ : Cubic}
variable {r : ℕ → ℕ → ℕ} {f f' : ℕ → ℕ}

variable (p Γ) in
/-- Conditions for pieces with fields `lt`, `vert`, `nb`. See `Seed.Division.Labels.mem`. -/
structure Labels (f : ℕ → ℕ) : Prop where
  lt : ∀ v ∈ Γ.G, f v < 2 ^ (p.hb * 5)
  vert : ∀ v ∈ Γ.G, p.vert (f v) = v
  nb : ∀ v ∈ Γ.G, ∀ j < 3, fld p.hb (f v) j = fld p.hb (f (Γ.n v j)) 3

lemma Labels.ext (h : Labels p Γ f) (h' : Labels p Γ f') (e : ∀ v ∈ Γ.G, ∀ t ≤ p.s, p.own (f v) t = p.own (f' v) t) :
    ∀ v ∈ Γ.G, f v = f' v := by
  have key (v) (hv : v ∈ Γ.G) : fld p.hb (f v) 3 = fld p.hb (f' v) 3 :=
    fld_ext (w := p.d) (n := p.s + 1) (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.mod_lt _ (Nat.two_pow_pos _))
      fun t ht => e v hv t (by omega)
  refine fun v hv => fld_ext (h.lt v hv) (h'.lt v hv) fun j hj => ?_
  obtain hj | rfl | rfl : j < 3 ∨ j = 3 ∨ j = 4 := by omega
  · rw [h.nb v hv j hj, h'.nb v hv j hj, key _ (Γ.mem v hv j hj)]
  · exact key v hv
  · exact (h.vert v hv).trans (h'.vert v hv).symm

lemma exists_labels (hG : ∀ v ∈ Γ.G, v < 2 ^ p.a) (hr : ∀ v ∈ Γ.G, ∀ t, r v t < 2 ^ p.d) :
    ∃ f, Labels p Γ f ∧ ∀ v ∈ Γ.G, ∀ t ≤ p.s, p.own (f v) t = r v t := by
  choose! H H1 H2 using fun v hv => exists_fld p.d (p.s + 1) (r v) (hr v hv)
  have le : 2 ^ p.a ≤ 2 ^ p.hb := Nat.pow_le_pow_right two_pos (by simp only [Par.hb, Par.d]; nlinarith)
  choose! f f1 f2 using fun v (hv : v ∈ Γ.G) =>
    exists_fld p.hb 5 (fun j => if j < 3 then H (Γ.n v j) else if j = 3 then H v else v) fun j => by
      split_ifs with hj
      exacts [H1 _ (Γ.mem v hv j hj), H1 v hv, (hG v hv).trans_le le]
  refine ⟨f, ⟨f1, fun v hv => f2 v hv 4 (by omega), fun v hv j hj => ?_⟩, fun v hv t ht => ?_⟩
  · simp [f2 v hv j (by omega), f2 _ (Γ.mem v hv j hj) 3, hj]
  · simp [Par.own, Par.nb, f2 v hv 3, H2 v hv t (by omega)]

lemma Labels.step_iff (h : Labels p Γ f) (hr : ∀ v ∈ Γ.G, ∀ t ≤ p.s, p.own (f v) t = r v t) {X : Finset ℕ}
    (hX : X ⊆ Γ.G.image f) {t v : ℕ} (ht : t < p.s) (hv : v ∈ Γ.G) (hx : f v ∈ X)
    (all : ∀ u ∈ Γ.G, r u t % 2 ^ p.a = r v t % 2 ^ p.a → f u ∈ X) :
    Step (2 ^ p.k) (2 ^ p.a) X p.own p.nb t (f v) ↔ Step (2 ^ p.k) (2 ^ p.a) Γ.G r (fun v j => r (Γ.n v j)) t v := by
  conv_rhs => rw [← h.vert v hv]
  have ind {P : ℕ → Prop} (hP : ∀ v ∈ Γ.G, P (f v)) : ∀ y ∈ X, P y := fun y hy => forall_mem_image.2 hP y (hX hy)
  refine step_congr p.vert (ind fun u hu => ind fun w hw e => ?_) (ind fun u hu => by rwa [h.vert u hu])
    (ind fun u hu s hs => by rw [h.vert u hu, hr u hu s (by omega)]) (ind fun u hu j hj s hs => ?_) hx
    fun u hu e => ⟨f u, all u hu (by rwa [h.vert v hv] at e), h.vert u hu⟩
  · rw [h.vert u hu, h.vert w hw] at e; rw [e]
  · rw [h.vert u hu, Par.nb, h.nb u hu j hj]; exact hr _ (Γ.mem u hu j hj) s (by omega)

variable (p Γ r f) in
/-- Construction for pieces used in `Seed.Division.Labels.sum_pieces`, `Seed.Division.Labels.bind_pieces`. -/
def pieces : Finset (Finset ℕ) := (Γ.G.image (r · p.s)).image fun A => image f {v ∈ Γ.G | r v p.s = A}

lemma Labels.inj (h : Labels p Γ f) : Set.InjOn f Γ.G := Set.LeftInvOn.injOn (f₁' := p.vert) h.vert

lemma Labels.mem (h : Labels p Γ f) {v A : ℕ} (hv : v ∈ Γ.G) : f v ∈ image f {v ∈ Γ.G | r v p.s = A} ↔ r v p.s = A := by
  simp only [mem_image, mem_filter]
  exact ⟨fun ⟨u, hu, e⟩ => h.inj hu.1 hv e ▸ hu.2, fun e => ⟨v, ⟨hv, e⟩, rfl⟩⟩

lemma Labels.sum_pieces {M : Type} [AddCommMonoid M] (h : Labels p Γ f) (F : Finset ℕ → M) :
    ∑ X ∈ pieces p Γ r f, F X = ∑ A ∈ Γ.G.image (r · p.s), F (image f {v ∈ Γ.G | r v p.s = A}) := by
  refine sum_image fun A hA B _ e => ?_
  obtain ⟨v, hv, rfl⟩ := mem_image.1 hA
  exact (h.mem hv).1 ((Finset.ext_iff.1 e _).1 ((h.mem hv).2 rfl))

lemma Labels.val (h : Labels p Γ f) (A : ℕ) :
    (image f {v ∈ Γ.G | r v p.s = A}).val = (Γ.G.filter (r · p.s = A)).val.map f :=
  image_val_of_injOn (h.inj.mono (filter_subset _ _))

lemma Labels.bind_pieces (h : Labels p Γ f) : (pieces p Γ r f).val.bind Finset.val = Γ.G.val.map f := by
  have (S : Finset ℕ) : S.val.map f = ∑ v ∈ S, {f v} := (Multiset.bind_singleton _ f).symm
  refine (h.sum_pieces Finset.val).trans ?_
  simp only [h.val, this]
  exact sum_fiberwise_of_maps_to (fun v hv => mem_image_of_mem (r · p.s) hv) _

lemma Labels.passes (h : Labels p Γ f) (hw : IsEdgeNumberingWire ports Γ.G Γ.n) (ht : Γ.IsTrue p γ r)
    (hr : ∀ v ∈ Γ.G, ∀ t ≤ p.s, p.own (f v) t = r v t) : ∀ X ∈ pieces p Γ r f, p.Passes ports X := by
  refine forall_mem_image.2 (forall_mem_image.2 fun u hu => ?_)
  have ind {P : ℕ → Prop} (hP : ∀ v ∈ Γ.G, r v p.s = r u p.s → P (f v)) :
      ∀ y ∈ image f {v ∈ Γ.G | r v p.s = r u p.s}, P y :=
    forall_mem_image.2 fun v hv => hP v (mem_filter.1 hv).1 (mem_filter.1 hv).2
  refine ⟨⟨f u, (h.mem hu).2 rfl⟩, ind fun v hv _ => h.lt v hv, ind fun v hv _ j hj no => ?_, ind fun v hv _ => ?_,
    ind fun v hv e t lt => ?_, ind fun v hv e t le => ?_, ind fun v hv _ => hr v hv _ le_rfl ▸ ht.last v hv,
    ind fun v hv e => ind fun w hw e' => by rw [hr v hv _ le_rfl, hr w hw _ le_rfl, e, e']⟩
  · rw [h.vert v hv] at no; rw [h.nb v hv j hj, hw.idle v hv j no]
  · rw [hr v hv 0 (Nat.zero_le _), ht.first v hv, h.vert v hv]
  · refine (h.step_iff hr (image_subset_image (filter_subset _ _)) lt hv ((h.mem hv).2 e)
      fun w hw e' => (h.mem hw).2 ?_).2 (ht.steps t lt v hv)
    rw [← (ht.inside w hw t lt.le).2, e', (ht.inside v hv t lt.le).2, e]
  · obtain ⟨m, e'⟩ := ht.inside v hv t le
    exact ⟨_, (h.mem m).2 (e'.trans e), by rw [h.vert _ m, hr v hv t le]⟩

theorem Labels.only (h : Labels p Γ f) (hs : OnSurface ports Γ.G ls γ) (hw : IsEdgeNumberingWire ports Γ.G Γ.n) (ht : Γ.Solves p r)
    (hr : ∀ v ∈ Γ.G, ∀ t ≤ p.s, p.own (f v) t = r v t) {H : Multiset (Finset ℕ)} (pass : ∀ X ∈ H, p.Passes ports X)
    (cover : (H.bind Finset.val).map p.vert = Γ.G.val)
    (paired : Paired (outerVertex ls ::ₘ (H.bind Finset.val).map (p.labelledPorts ports))) : H = (pieces p Γ r f).val := by
  have nd : ((H.bind Finset.val).map p.vert).Nodup := cover ▸ Γ.G.nodup
  have inY {X y} (hX : X ∈ H) (hy : y ∈ X) : y ∈ H.bind Finset.val := Multiset.mem_bind.2 ⟨X, hX, hy⟩
  have inG {y} (hy : y ∈ H.bind Finset.val) : p.vert y ∈ Γ.G := by
    rw [mem_def, ← cover]; exact Multiset.mem_map_of_mem _ hy
  have disj {X X' y} (hX : X ∈ H) (hX' : X' ∈ H.erase X) (hy : y ∈ X) : y ∉ X' := fun hy' => by
    have := nd.of_map _
    rw [← Multiset.cons_erase hX, Multiset.cons_bind, Multiset.nodup_add] at this
    exact Multiset.disjoint_left.1 this.2.2 hy (Multiset.mem_bind.2 ⟨X', hX', hy'⟩)
  have (v) (hv : v ∈ Γ.G) : ∃ y ∈ H.bind Finset.val, p.vert y = v := by rwa [← Multiset.mem_map, cover]
  choose! f' f1 f2 using this
  have inv {y} (hy : y ∈ H.bind Finset.val) : f' (p.vert y) = y :=
    Multiset.inj_on_of_nodup_map nd _ (f1 _ (inG hy)) _ hy (f2 _ (inG hy))
  have inX (v) (hv : v ∈ Γ.G) : ∃ X ∈ H, f' v ∈ X := Multiset.mem_bind.1 (f1 v hv)
  choose! P P1 P2 using inX
  have ps (v hv) := pass _ (P1 v hv)
  have lab : Labels p Γ f' := by
    refine ⟨fun v hv => (ps v hv).lt _ (P2 v hv), f2, fun v hv j hj => ?_⟩
    by_cases! ex : ∀ e b, (ports v)[j]? ≠ some (.inr e, b)
    · rw [hw.idle v hv j ex]; exact (ps v hv).idle _ (P2 v hv) j hj (by rwa [f2 v hv])
    obtain ⟨e, b, he⟩ := ex
    have : (p.labelledPorts ports (f' v))[j]? = _ := List.getElem?_mapIdx ..
    rw [f2 v hv, he] at this
    obtain ⟨_, m, hd⟩ := mem_allPorts.1 (edge_mem paired
      (mem_allPorts.2 ⟨_, Multiset.mem_map_of_mem _ (f1 v hv), List.mem_of_getElem? this⟩))
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 m
    obtain ⟨i, hi, eq⟩ := List.mem_mapIdx.1 hd
    have m := List.getElem_mem hi
    generalize (ports (p.vert y))[i] = d at m eq
    obtain ⟨_ | e', b'⟩ := d
    · simp at eq
    simp only [Sum.map_inr, Prod.mk.injEq, Sum.inr.injEq] at eq
    obtain ⟨⟨rfl, eq⟩, rfl⟩ := eq
    rw [hs.owner (Γ.mem v hv j hj) (inG hy) (hw.edge v hv j _ _ he) m, inv hy]
    cases b <;> simp at eq <;> omega
  have all {X v t} (hX : X ∈ H) (hv : f' v ∈ X) (le : t ≤ p.s) (u) (hu : u ∈ Γ.G)
      (e : p.own (f' u) t % 2 ^ p.a = p.own (f' v) t % 2 ^ p.a) : f' u ∈ X := by
    obtain ⟨y, hy, e1⟩ := (pass X hX).inside _ hv t le
    obtain ⟨y', hy', e2⟩ := (ps u hu).inside _ (P2 u hu) t le
    obtain rfl : y' = y := by rw [← inv (inY (P1 u hu) hy'), e2, e, ← e1, inv (inY hX hy)]
    obtain rfl : P u = X := by_contra fun ne => disj hX ((Multiset.mem_erase_of_ne ne).2 (P1 u hu)) hy hy'
    exact P2 u hu
  have sub {X} (hX : X ∈ H) : X ⊆ Γ.G.image f' := fun y hy => mem_image.2 ⟨_, inG (inY hX hy), inv (inY hX hy)⟩
  have sol : Γ.Solves p fun v => p.own (f' v) :=
    ⟨fun v hv => ((ps v hv).first _ (P2 v hv)).trans (f2 v hv), fun t lt v hv =>
      (lab.step_iff (fun _ _ _ _ => rfl) (sub (P1 v hv)) lt hv (P2 v hv) (all (P1 v hv) (P2 v hv) lt.le)).1
        ((ps v hv).step _ (P2 v hv) t lt), fun v hv => (ps v hv).last _ (P2 v hv)⟩
  have eq := lab.ext h fun v hv t le => (sol.unique ht v hv t le).trans (hr v hv t le).symm
  have rs (v) (hv : v ∈ Γ.G) : p.own (f' v) p.s = r v p.s := sol.unique ht v hv _ le_rfl
  have key {X v} (hX : X ∈ H) (hv : v ∈ Γ.G) (m : f' v ∈ X) : image f {u ∈ Γ.G | r u p.s = r v p.s} = X := by
    refine subset_antisymm (image_subset_iff.2 fun u hu => ?_) fun y hy => ?_
    · obtain ⟨hu, e⟩ := mem_filter.1 hu
      exact eq u hu ▸ all hX m le_rfl u hu (by rw [rs u hu, rs v hv, e])
    · obtain ⟨u, hu, rfl⟩ := mem_image.1 (sub hX hy)
      rw [eq u hu, h.mem hu, ← rs u hu, ← rs v hv, (pass X hX).one _ m _ hy]
  refine (Multiset.Nodup.ext (Multiset.nodup_iff_ne_cons_cons.2 fun X H' e => ?_) (Finset.nodup _)).2 fun X => ⟨fun hX => ?_, ?_⟩
  · have hX : X ∈ H := by simp [e]
    obtain ⟨y, hy⟩ := (pass X hX).nonempty
    exact disj hX (by simp [e]) hy hy
  · obtain ⟨y, hy⟩ := (pass X hX).nonempty
    obtain ⟨v, hv, rfl⟩ := mem_image.1 (sub hX hy)
    exact mem_image.2 ⟨_, mem_image_of_mem _ hv, key hX hv hy⟩
  · intro hX
    obtain ⟨_, hA, rfl⟩ := mem_image.1 hX
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hA
    rw [key (P1 v hv) hv (P2 v hv)]; exact P1 v hv

end GaussianFoundations.Seed.Division
