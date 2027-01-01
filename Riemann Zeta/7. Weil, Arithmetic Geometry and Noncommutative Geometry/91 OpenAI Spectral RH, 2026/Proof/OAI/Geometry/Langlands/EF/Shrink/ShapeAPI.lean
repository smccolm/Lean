-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.Geometry.Langlands.EF.Shrink.Basket.Fibers
public import OAI.Geometry.Langlands.EF.Shrink.Tile

/-!
# Shape API for Shrink
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.Geometry.Langlands.EF.Shrink

variable {d k s d' : ℕ}

/-- A finite repertoire of tiles, with occurrences (`events`) indexed
locally over each base graph. -/
structure Pattern (d k : ℕ) where
  /-- Field of `Pattern` with type `Basket d k`. See `EF.Shrink.Pattern.Layout.tally_eq`, `EF.Shrink.Estimate.cells`. -/
  events : Basket d k
  /-- Field of `Pattern` with type `events.Key → Tile`. See `EF.Shrink.Shape.sum_strandWidth`, `EF.Shrink.Shape.strand_expansion`. -/
  tile : events.Key → Tile

namespace Pattern
variable (p : Pattern d k) {G : Base d k}

/-- In shape api, `kind` denotes `p.tile (p.events.key t)`. See `EF.Shrink.Pattern.Layout.tally_eq`, `EF.Shrink.Estimate.cells`. -/
abbrev kind (t : p.events.Obj G) := p.tile (p.events.key t)

/-- In shape api, `Node` denotes `Σ t : p.events.Obj G, (p.kind t).Node`. See `EF.Shrink.Shape.Loom.node_back`, `EF.Shrink.Shape.total_nodeWeight`. -/
abbrev Node (G) := Σ t : p.events.Obj G, (p.kind t).Node
/-- In shape api, `Dem` denotes `Σ t : p.events.Obj G, (p.kind t).Dem`. See `EF.Shrink.Estimate.fiber`, `EF.Shrink.Shape.Reset.meets`. -/
abbrev Dem (G) := Σ t : p.events.Obj G, (p.kind t).Dem
/-- In shape api, `Sup` denotes `Σ t : p.events.Obj G, (p.kind t).Sup`. See `EF.Shrink.Shape.Loom.height_le`, `EF.Shrink.Shape.Loom.node_back`. -/
abbrev Sup (G) := Σ t : p.events.Obj G, (p.kind t).Sup
/-- In shape api, `Kept` denotes `Σ t : p.events.Obj G, (p.kind t).Kept b`. See `EF.Shrink.Shape.site_same`, `EF.Shrink.Shape.Loom.arc_free`. -/
abbrev Kept (b : Bool) (G) := Σ t : p.events.Obj G, (p.kind t).Kept b

/-- In shape api, `nodes` denotes `p.events.sigma fun i => (p.tile i).Node`. See `EF.Shrink.Pattern.reach_dport`, `EF.Shrink.Pattern.reach_sport`. -/
abbrev nodes := p.events.sigma fun i => (p.tile i).Node
/-- In shape api, `demands` denotes `p.events.sigma fun i => (p.tile i).Dem`. See `EF.Shrink.Pattern.reach_dport`, `EF.Shrink.Shape.reach_atJoint`. -/
abbrev demands := p.events.sigma fun i => (p.tile i).Dem
/-- In shape api, `supplies` denotes `p.events.sigma fun i => (p.tile i).Sup`. See `EF.Shrink.Pattern.reach_sport`, `EF.Shrink.Pattern.reach_forget`. -/
abbrev supplies := p.events.sigma fun i => (p.tile i).Sup
/-- In shape api, `kept` denotes `p.events.sigma fun i => (p.tile i).Kept b`. See `EF.Shrink.Pattern.reach_forget`, `EF.Shrink.Pattern.Layout.reach_endpt`. -/
abbrev kept (b : Bool) := p.events.sigma fun i => (p.tile i).Kept b

/-- In shape api, `dport` denotes `⟨e.1, (p.kind _).dport e.2 b⟩`. See `EF.Shrink.Pattern.reach_dport`, `EF.Shrink.Shape.site_atJoint`. -/
def dport (e : p.Dem G) (b : Bool) : p.Node G := ⟨e.1, (p.kind _).dport e.2 b⟩
/-- In shape api, `sport` denotes `⟨e.1, (p.kind _).sport e.2 b⟩`. See `EF.Shrink.Pattern.reach_sport`, `EF.Shrink.Shape.Loom.back_supPort`. -/
def sport (e : p.Sup G) (b : Bool) : p.Node G := ⟨e.1, (p.kind _).sport e.2 b⟩
/-- In shape api, `keep` denotes `(p.kind _).keep b e.2`. -/
def keep (b : Bool) (e : p.Sup G) := (p.kind _).keep b e.2
/-- In shape api, `forget` denotes `⟨e.1, e.2.val⟩`. See `EF.Shrink.Pattern.reach_forget`, `EF.Shrink.Shape.outWidth_release`. -/
def forget {b : Bool} (e : p.Kept b G) : p.Sup G := ⟨e.1, e.2.val⟩

theorem reach_dport (b : Bool) : p.demands.Reach p.nodes (fun _ e => p.dport e b) :=
  .rooted _ _ (fun _ _ => rfl)
    (p.demands.here_key.map (fun i => (⟨i.1, (p.tile _).dport i.2 b⟩ : p.nodes.Key)))

theorem reach_sport (b : Bool) : p.supplies.Reach p.nodes (fun _ e => p.sport e b) :=
  .rooted _ _ (fun _ _ => rfl)
    (p.supplies.here_key.map (fun i => (⟨i.1, (p.tile _).sport i.2 b⟩ : p.nodes.Key)))

theorem reach_forget (b : Bool) :
    (p.kept b).Reach p.supplies (fun _ e => p.forget e) :=
  .rooted _ _ (fun _ _ => rfl)
    ((p.kept b).here_key.map (fun i => (⟨i.1, i.2.val⟩ : p.supplies.Key)))

end Pattern

/-- A local replacement rule: `d` incoming graph degree; `k` bits of copies;
`d'` outgoing degree; `s` segments per old arc.

* Demand edges over all events are the old arcs subdivided into `s` segments
  (`chain`). Each joint between segments has a meeting site, as do the initial
  and final endpoints; place old sites and tile nodes so that the corresponding
  ends meet there.
* Kept supply edges are released as new arcs; other supply endpoints meet.
* There are two placements, indexed by a boolean, selected globally **after**
  the assignment of demands.
* All data is local (even the permutations), in the sense of `Basket.Reach`. -/
structure Shape (d k d' s : ℕ) where
  /-- Field of `Shape` with type `Pattern d k`. See `EF.Shrink.Shape.old_item`, `EF.Shrink.Shape.site_same`. -/
  pat : Pattern d k
  /-- Field of `Shape` with type `Basket d k`. See `EF.Shrink.Shape.Four.four`, `EF.Shrink.Shape.used_here`. -/
  out : Basket d k
  /-- Field of `Shape` with type `Base d k) : pat.Dem G ≃ G.OldArc × Fin s`. See `EF.Shrink.Estimate.fiber`, `EF.Shrink.Shape.demand`. -/
  chain (G : Base d k) : pat.Dem G ≃ G.OldArc × Fin s
  /-- Field of `Shape` with type `Bool) (G : Base d k) : G.Old → out.Obj G`. See `EF.Shrink.Shape.pinOwner_slot`, `EF.Shrink.Shape.site_endJoint`. -/
  send (b : Bool) (G : Base d k) : G.Old → out.Obj G
  /-- Field of `Shape` with type `Bool) (G : Base d k) : pat.Node G → out.Obj G`. See `EF.Shrink.Shape.site_atJoint`, `EF.Shrink.Shape.Loom.node_back`. -/
  place (b : Bool) (G : Base d k) : pat.Node G → out.Obj G
  /-- Field of `Shape` with type `Bool) (G : Base d k) : G.OldArc × Fin (s + 1) → out.Obj G`. See `EF.Shrink.Shape.strandSite`. -/
  meet (b : Bool) (G : Base d k) : G.OldArc × Fin (s + 1) → out.Obj G
  /-- Field of `Shape` with type `Bool) (G : Base d k) : Equiv.Perm (out.Obj G × Fin d')`. See `EF.Shrink.Shape.Loom.feed_back`, `EF.Shrink.Shape.Loom.post_total`. -/
  rot (b : Bool) (G : Base d k) : Equiv.Perm (out.Obj G × Fin d')
  /-- Field of `Shape` with type `Bool) (G : Base d k) : pat.Kept b G ↪ (out.Obj G × Fin d')`. See `EF.Shrink.Shape.Loom.arc_free`, `EF.Shrink.Shape.outWidth_zero`. -/
  release (b : Bool) (G : Base d k) : pat.Kept b G ↪ (out.Obj G × Fin d')

  s_pos : 0 < s
  key_bound : Fintype.card out.Key ≤ 2 ^ k
  first (b G e) : meet b G (e, 0) = send b G e.1
  last (b G e) : meet b G (e, Fin.last s) = send b G (G.oldRot e).1
  dsrc (b G e) :
    place b G (pat.dport e false) = meet b G ((chain G e).1, (chain G e).2.castSucc)
  ddst (b G e) :
    place b G (pat.dport e true) = meet b G ((chain G e).1, (chain G e).2.succ)
  internal (b G e) : pat.keep b e = false →
    place b G (pat.sport e false) = place b G (pat.sport e true)
  rsrc (b G e) :
    (release b G e).1 = place b G (pat.sport (pat.forget e) false)
  rdst (b G e) :
    (rot b G (release b G e)).1 = place b G (pat.sport (pat.forget e) true)

  reach_chain : pat.demands.Reach ((Basket.oldArc d k).prod (Fin s))
    (fun G e => chain G e)
  reach_send (b) : (Basket.old d k).Reach out (send b)
  reach_place (b) : pat.nodes.Reach out (place b)
  reach_meet (b) : ((Basket.oldArc d k).prod (Fin (s + 1))).Reach out (meet b)
  reach_rot (b) :
    (out.prod (Fin d')).Reach (out.prod (Fin d')) (fun G x => rot b G x)
  reach_release (b) :
    (pat.kept b).Reach (out.prod (Fin d')) (fun G e => release b G e)

namespace Shape
variable (S : Shape d k d' s)

/-- In shape api, `New` denotes `S.out.Obj G`. See `EF.Shrink.Shape.Four.four`, `EF.Shrink.Shape.site_same`. -/
abbrev New (G) := S.out.Obj G
/-- In shape api, `NewArc` denotes `S.New G × Fin d'`. See `EF.Shrink.Shape.outWidth_sum`, `EF.Shrink.Shape.Loom.arc_free`. -/
abbrev NewArc (G) := S.New G × Fin d'

/-- In shape api, `Spectral` denotes `∀ i, (S.pat.tile i).Spectral W ρ`. See `EF.Shrink.Shape.Four.four`, `EF.Shrink.Shape.Four.exists_shape`. -/
def Spectral (W : Distances) (ρ : ℝ) : Prop :=
  ∀ i, (S.pat.tile i).Spectral W ρ

/-- Bundle repacking. There are few output sites when the marking is sparse.
Each event uses a single base arc; if its source is marked the demand is a
singleton. -/
structure Repacking : Prop where
  segments : s = 1
  bundle : ∀ i, (S.pat.tile i).Bundle
  bound : ∃ C : ℕ, ∀ G, Fintype.card (S.New G) ≤
    Fintype.card G.V + C * Fintype.card {v // G.mark v = true}
  along (G) (t : S.pat.events.Obj G) :
    ∃ a : G.Arc,
      (∀ e, G.base (S.chain G ⟨t, e⟩).1 = a) ∧
      (G.mark a.1 = true → Subsingleton (S.pat.kind t).Dem)

end Shape

/-- The three geometric moves.

Note that the new number of arcs in a Four step is `2^20` times the old one,
whereas the spectral factor is strictly less than the reciprocal. For Reset
the number drops by a factor growing like `2^n`, at a spectral cost which is
at most a constant times `2^n`. -/
structure ShapeAPI (W : Distances) : Prop where
  four (n : ℕ) :
    ∃ S : Shape (2 ^ n) (n + 4) (2 ^ (20 + n + (n + 4))) 1,
      S.Spectral W (0.998 / 2 ^ 20) ∧
      ∀ G, Fintype.card (S.New G) = Fintype.card G.V
  reset : ∃ N ≥ (4 : ℕ), ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
    ∃ S : Shape (2 ^ n) n (2 ^ N) 3,
      S.Spectral W (C * 2 ^ n) ∧
      ∀ G, Fintype.card (S.New G) = Fintype.card G.Old
  repack (n k : ℕ) :
    ∃ S : Shape (2 ^ n) k (2 ^ (3 + n)) 1, S.Repacking

end OAI.Geometry.Langlands.EF.Shrink
