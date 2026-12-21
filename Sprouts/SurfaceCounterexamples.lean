/-
Copyright (c) 2026 Ashish Bora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ashish Bora
-/

/-!
# Minimal Orientable Invariance Counterexamples & Depth-3 Reachability (Theorem 5)

Kernel-verified (`decide`, zero `ofReduceBool`, standard Lean 4 axioms only) exact Sprague–Grundy
nimber and Misère W/L outcome certificates for the orientable Surface Sprouts transition system
(Kind I, Kind II.A.(a), Kind II.B.1.(a) of Lemoine & Viennot, `arXiv:0812.0081`):

1. **Minimal isolated nimber flip (`L = 5`):** `[(-3,), (-1,), (-1,)]` has
   `G_S = 2 ≠ 4 = G_T` (`thm5_minimal_isolated_nimber_flip`).
2. **Minimal isolated normal-play W/L flip (`L = 6`):** `C_{2,1,2,1} = [(-2, -1, -2, -1)]` has
   `G_S = 0` (P-position) vs. `G_T = 3` (N-position) (`thm5_minimal_isolated_wl_flip`).
3. **Minimal Misère orientable W/L flip (`L = 8`):** `[(-2, -1, -2, -1)] + [(-1, -1)]` flips
   from Misère **L** (second player wins) on `S²` to Misère **W** (first player wins) on `T¹`
   (`thm5_minimal_misere_wl_flip`).
4. **Depth-3 reachability from `Start_3`:** Within 3 planar moves from `Start_3`, play reaches
   `P* = ([(-2, 0, -2, 1)], [(0, 1)])`, which flips from `G_S = 0` (P-pos) to `G_T = 3` (N-pos)
   when its outer region carries a handle (`thm5_depth3_reachability_start3`).
-/

namespace Sprouts.SurfaceCounterexamples

/-! ### Exact Orientable Surface Sprouts Engine (`Nat`-encoded vertices) -/

/-- Vertex encoding:
- `0` = 3-life isolated spot (`-3`)
- `1` = 2-life vertex (`-2`)
- `2` = lone 1-life vertex (`-1`, partner already dead or absent)
- `n + 3` = paired 1-life vertex with identifier `n` -/
abbrev Vertex := Nat
abbrev Boundary := List Vertex
/-- Orientable region: `(genus, boundaries)`. -/
abbrev Region := Nat × List Boundary
/-- Orientable Surface Sprouts position: list of regions. -/
abbrev Pos := List Region

def vTHREE : Vertex := 0
def vTWO   : Vertex := 1
def vLONE  : Vertex := 2

/-- Lexicographic comparison on `List Nat`. -/
def cmpListNat : List Nat → List Nat → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs =>
    match compare a b with
    | .eq => cmpListNat as bs
    | o => o

/-- Lexicographic comparison on `List (List Nat)`. -/
def cmpListListNat : List (List Nat) → List (List Nat) → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs =>
    match cmpListNat a b with
    | .eq => cmpListListNat as bs
    | o => o

/-- Lexicographic comparison on `Region`. -/
def cmpRegion (r1 r2 : Region) : Ordering :=
  match compare r1.1 r2.1 with
  | .eq => cmpListListNat r1.2 r2.2
  | o => o

/-- Insertion sort using a comparison function. -/
def insertBy {α : Type} (cmp : α → α → Ordering) (x : α) : List α → List α
  | [] => [x]
  | y :: ys =>
    match cmp x y with
    | .gt => y :: insertBy cmp x ys
    | _ => x :: y :: ys

def sortBy {α : Type} (cmp : α → α → Ordering) : List α → List α
  | [] => []
  | x :: xs => insertBy cmp x (sortBy cmp xs)

/-- Remove consecutive duplicates from a sorted list. -/
def dedupSorted {α : Type} [BEq α] : List α → List α
  | [] => []
  | [x] => [x]
  | x :: y :: rest =>
    if x == y then dedupSorted (y :: rest) else x :: dedupSorted (y :: rest)

def sortDedupPos (ps : List Pos) : List Pos :=
  let cmpPos : Pos → Pos → Ordering := fun p1 p2 =>
    let rec go : Pos → Pos → Ordering
      | [], [] => .eq
      | [], _ :: _ => .lt
      | _ :: _, [] => .gt
      | a :: as, b :: bs =>
        match cmpRegion a b with
        | .eq => go as bs
        | o => o
    go p1 p2
  dedupSorted (sortBy cmpPos ps)

/-- Minimal cyclic rotation of a boundary. -/
def minRot (b : Boundary) : Boundary :=
  let n := b.length
  if n ≤ 1 then b
  else
    let rec go : Nat → Boundary → Boundary → Boundary
      | 0, _, best => best
      | k + 1, cur, best =>
        let best' := match cmpListNat cur best with | .lt => cur | _ => best
        match cur with
        | [] => best'
        | x :: xs => go k (xs ++ [x]) best'
    go n b b

/-- Count lives in a single region (paired 1-life vertices appearing twice count once). -/
def regLives (bs : List Boundary) : Nat :=
  let rec goB (seen : List Nat) (acc : Nat) : List Vertex → List Nat × Nat
    | [] => (seen, acc)
    | v :: vs =>
      if v == 0 then goB seen (acc + 3) vs
      else if v == 1 then goB seen (acc + 2) vs
      else if v == 2 then goB seen (acc + 1) vs
      else if seen.contains v then goB seen acc vs
      else goB (v :: seen) (acc + 1) vs
  let rec goBs (seen : List Nat) (acc : Nat) : List Boundary → Nat
    | [] => acc
    | b :: rest =>
      let (seen', acc') := goB seen acc b
      goBs seen' acc' rest
  goBs [] 0 bs

/-- Count occurrences of vertex `v` across all regions. -/
def countOcc (regs : Pos) (v : Vertex) : Nat :=
  regs.foldl (fun acc r =>
    r.2.foldl (fun acc2 b =>
      b.foldl (fun acc3 x => if x == v then acc3 + 1 else acc3) acc2) acc) 0

/-- Relabel all paired vertices (`v ≥ 3`) sequentially as `3, 4, ...` by first appearance. -/
def relabelPos (regs : Pos) : Pos :=
  let lookupOrAdd (mp : List (Nat × Nat)) (nxt : Nat) (v : Nat) : List (Nat × Nat) × Nat × Nat :=
    match mp.find? (fun p => p.1 == v) with
    | some (_, id) => (mp, nxt, id)
    | none => ((v, nxt) :: mp, nxt + 1, nxt)
  let rec goV (mp : List (Nat × Nat)) (nxt : Nat) : List Vertex → List (Nat × Nat) × Nat × List Vertex
    | [] => (mp, nxt, [])
    | v :: vs =>
      if v < 3 then
        let (mp', nxt', vs') := goV mp nxt vs
        (mp', nxt', v :: vs')
      else
        let (mp1, nxt1, v') := lookupOrAdd mp nxt v
        let (mp2, nxt2, vs') := goV mp1 nxt1 vs
        (mp2, nxt2, v' :: vs')
  let rec goBs (mp : List (Nat × Nat)) (nxt : Nat) : List Boundary → List (Nat × Nat) × Nat × List Boundary
    | [] => (mp, nxt, [])
    | b :: bs =>
      let (mp1, nxt1, b') := goV mp nxt b
      let (mp2, nxt2, bs') := goBs mp1 nxt1 bs
      (mp2, nxt2, b' :: bs')
  let rec goRs (mp : List (Nat × Nat)) (nxt : Nat) : Pos → Pos
    | [] => []
    | (g, bs) :: rs =>
      let (mp1, nxt1, bs') := goBs mp nxt bs
      (g, bs') :: goRs mp1 nxt1 rs
  goRs [] 3 regs

/-- Canonicalize an orientable region (up to boundary rotations and global orientation reversal). -/
def canonOrientRegion (r : Region) : Region :=
  let bs1 := sortBy cmpListNat (r.2.map minRot)
  let bs2 := sortBy cmpListNat (r.2.map (fun b => minRot b.reverse))
  match cmpListListNat bs1 bs2 with
  | .gt => (r.1, bs2)
  | _ => (r.1, bs1)

/-- Mask paired vertices (`v ≥ 3`) to `3` for structural tie-breaking before relabeling. -/
def maskBound (b : Boundary) : Boundary :=
  b.map (fun v => if v ≥ 3 then 3 else v)

def bestMaskedRot (b : Boundary) : Boundary :=
  let n := b.length
  if n ≤ 1 then b
  else
    let rec go : Nat → Boundary → Boundary → Boundary
      | 0, _, best => best
      | k + 1, cur, best =>
        let best' :=
          match cmpListNat (maskBound cur) (maskBound best) with
          | .lt => cur
          | .eq => match cmpListNat cur best with | .lt => cur | _ => best
          | .gt => best
        match cur with
        | [] => best'
        | x :: xs => go k (xs ++ [x]) best'
    go n b b

def cmpMaskedBound (b1 b2 : Boundary) : Ordering :=
  match compare b1.length b2.length with
  | .eq => cmpListNat (maskBound b1) (maskBound b2)
  | o => o

def preCanonRegion (r : Region) : Region :=
  let o1 := sortBy cmpMaskedBound (r.2.map bestMaskedRot)
  let o2 := sortBy cmpMaskedBound (r.2.map (fun b => bestMaskedRot b.reverse))
  match cmpListListNat (o1.map maskBound) (o2.map maskBound) with
  | .gt => (r.1, o2)
  | _ => (r.1, o1)

def cmpPreRegion (r1 r2 : Region) : Ordering :=
  match compare r1.1 r2.1 with
  | .eq =>
    match compare r1.2.length r2.2.length with
    | .eq => cmpListListNat (r1.2.map maskBound) (r2.2.map maskBound)
    | o => o
  | o => o

/-- Normalize an orientable Surface Sprouts position:
1. Drop empty boundaries and dead regions (`≤ 1` life).
2. Convert singleton paired vertices (`count = 1`) to `vLONE = 2`.
3. Structurally orient/sort regions, relabel paired vertices `3, 4, ...`, exact canonicalize,
   sort, and relabel again. -/
def normalizePos (regs : Pos) : Pos :=
  let liveRegs : Pos := regs.filterMap fun (g, bs) =>
    let nb := bs.filter (fun b => !b.isEmpty)
    if nb.isEmpty || regLives nb ≤ 1 then none else some (g, nb)
  if liveRegs.isEmpty then []
  else
    let cleaned : Pos := liveRegs.map fun (g, bs) =>
      (g, bs.map fun b => b.map fun v =>
        if v ≥ 3 && countOcc liveRegs v == 1 then vLONE else v)
    let pre := sortBy cmpPreRegion (cleaned.map preCanonRegion)
    let rel := relabelPos pre
    let fin := sortBy cmpRegion (rel.map canonOrientRegion)
    relabelPos fin

/-- Fresh paired vertex ID strictly larger than all IDs in `pos`. -/
def freshId (pos : Pos) : Nat :=
  let mx := pos.foldl (fun acc r =>
    r.2.foldl (fun acc2 b =>
      b.foldl (fun acc3 v => if v > acc3 then v else acc3) acc2) acc) 2
  mx + 1

/-- Remove dead paired vertices from all boundaries of all regions. -/
def removeDead (regs : Pos) (dead : List Nat) : Pos :=
  if dead.isEmpty then regs
  else regs.map fun (g, bs) => (g, bs.map fun b => b.filter fun v => !dead.contains v)

/-- List of all `2^n` bipartitions `(O1, O2)` of a list of boundaries. -/
def bipartitions {α : Type} : List α → List (List α × List α)
  | [] => [([], [])]
  | x :: xs =>
    let rest := bipartitions xs
    rest.map (fun (a, b) => (x :: a, b)) ++ rest.map (fun (a, b) => (a, x :: b))

/-- Exact orientable Surface Sprouts move generator (Kind I, Kind II.A.(a), Kind II.B.1.(a)),
returning the sorted, deduplicated list of normalized successor positions. -/
def orientMoves (pos : Pos) : List Pos :=
  let nxt := freshId pos
  let numRegs := pos.length
  let perReg (rIdx : Nat) : List Pos :=
    match pos[rIdx]? with
    | none => []
    | some (g, bounds) =>
      let otherRegs := pos.take rIdx ++ pos.drop (rIdx + 1)
      let nb := bounds.length
      -- Kind I: link two distinct boundaries p < q
      let kindI : List Pos :=
        (List.range nb).flatMap fun p =>
          match bounds[p]? with
          | none => []
          | some bp =>
            (List.range nb).flatMap fun q =>
              if p < q then
                match bounds[q]? with
                | none => []
                | some bq =>
                  let otherBs :=
                    (List.range nb).filterMap fun k =>
                      if k != p && k != q then bounds[k]? else none
                  (List.range bp.length).flatMap fun i =>
                    match bp[i]? with
                    | none => []
                    | some u =>
                      (List.range bq.length).filterMap fun j =>
                        match bq[j]? with
                        | none => none
                        | some v =>
                          if u ≥ 3 && u == v then none
                          else
                            let c := nxt
                            let uNew := nxt + 1
                            let vNew := nxt + 2
                            let (walkP, deadP) :=
                              if u == vTHREE then ([vTWO], [])
                              else if u == vTWO then
                                ([uNew] ++ bp.drop (i + 1) ++ bp.take i ++ [uNew], [])
                              else
                                (bp.drop (i + 1) ++ bp.take i, if u ≥ 3 then [u] else [])
                            let (walkQ, deadQ) :=
                              if v == vTHREE then ([vTWO], [])
                              else if v == vTWO then
                                ([vNew] ++ bq.drop (j + 1) ++ bq.take j ++ [vNew], [])
                              else
                                (bq.drop (j + 1) ++ bq.take j, if v ≥ 3 then [v] else [])
                            let merged := walkP ++ [c] ++ walkQ ++ [c]
                            let newRegs := removeDead (otherRegs ++ [(g, otherBs ++ [merged])]) (deadP ++ deadQ)
                            some (normalizePos newRegs)
              else []
      -- Kind II: link boundary p to itself at i ≤ j
      let kindII : List Pos :=
        (List.range nb).flatMap fun p =>
          match bounds[p]? with
          | none => []
          | some bp =>
            let otherBs := bounds.take p ++ bounds.drop (p + 1)
            let bparts := bipartitions otherBs
            (List.range bp.length).flatMap fun i =>
              match bp[i]? with
              | none => []
              | some u =>
                (List.range bp.length).flatMap fun j =>
                  if i ≤ j then
                    match bp[j]? with
                    | none => []
                    | some v =>
                      if i == j && u != vTHREE && u != vTWO then []
                      else if i != j && u ≥ 3 && u == v then []
                      else
                        let c := nxt
                        let uNew := nxt + 1
                        let vNew := nxt + 2
                        let (b1, b2, dead) :=
                          if i == j then
                            if u == vTHREE then ([uNew, c], [uNew, c], [])
                            else (bp.drop (i + 1) ++ bp.take i ++ [c], [c], [])
                          else
                            let mid := (bp.drop (i + 1)).take (j - i - 1)
                            let wrap := bp.drop (j + 1) ++ bp.take i
                            let (uKeep, dU) :=
                              if u == vTWO then ([uNew], [])
                              else ([], if u ≥ 3 then [u] else [])
                            let (vKeep, dV) :=
                              if v == vTWO then ([vNew], [])
                              else ([], if v ≥ 3 then [v] else [])
                            (vKeep ++ wrap ++ uKeep ++ [c], uKeep ++ mid ++ vKeep ++ [c], dU ++ dV)
                        -- II.A.(a): T^g -> T^k + T^(g - k), 0 ≤ k ≤ g
                        let sepMoves : List Pos :=
                          bparts.flatMap fun (o1, o2) =>
                            (List.range (g + 1)).map fun k =>
                              let r1 : Region := (k, o1 ++ [b1])
                              let r2 : Region := (g - k, o2 ++ [b2])
                              normalizePos (removeDead (otherRegs ++ [r1, r2]) dead)
                        -- II.B.1.(a): T^g -> T^(g - 1) for g ≥ 1
                        let nonSepMoves : List Pos :=
                          if g ≥ 1 then
                            let rNew : Region := (g - 1, otherBs ++ [b1, b2])
                            [normalizePos (removeDead (otherRegs ++ [rNew]) dead)]
                          else []
                        sepMoves ++ nonSepMoves
                  else []
      kindI ++ kindII
  sortDedupPos ((List.range numRegs).flatMap perReg)

/-! ### Mathematical Game-Theoretic Predicates & Kernel-Verified Certificates -/

/-- Exact Sprague–Grundy nimber predicate: `HasNimber p v` holds iff every legal move from `p`
has a nimber distinct from `v`, and every `j < v` is achieved by some legal move from `p`. -/
inductive HasNimber : Pos → Nat → Prop where
  | mk {p : Pos} {v : Nat}
      (f : Pos → Nat) (g : Nat → Pos)
      (avoid_nim : ∀ q ∈ orientMoves p, HasNimber q (f q))
      (avoid_ne : ∀ q ∈ orientMoves p, f q ≠ v)
      (cover_mem : ∀ j < v, g j ∈ orientMoves p)
      (cover_nim : ∀ j < v, HasNimber (g j) j) :
      HasNimber p v

/-- Uniqueness of Sprague–Grundy nimbers. -/
theorem HasNimber_unique {p : Pos} {v1 v2 : Nat}
    (h1 : HasNimber p v1) (h2 : HasNimber p v2) : v1 = v2 := by
  induction h1 generalizing v2 with
  | @mk p v1 f1 g1 _ avoid_ne1 cover_mem1 _ ih1 ih2 =>
    cases h2 with
    | mk f2 g2 avoid_nim2 avoid_ne2 cover_mem2 cover_nim2 =>
      by_cases hlt : v1 < v2
      · have hq := cover_mem2 v1 hlt
        have heq := ih1 (g2 v1) hq (cover_nim2 v1 hlt)
        exact absurd heq (avoid_ne1 (g2 v1) hq)
      · by_cases hgt : v2 < v1
        · have hq := ih2 v2 hgt (avoid_nim2 _ (cover_mem1 v2 hgt))
          exact absurd hq.symm (avoid_ne2 _ (cover_mem1 v2 hgt))
        · omega

/-! Mutual inductive Misère W/L outcome predicates (`[]` has no moves so previous player lost,
meaning current player WINS). -/
mutual
  inductive IsMisereWin : Pos → Prop where
    | empty : IsMisereWin []
    | move {p q : Pos} (hq : q ∈ orientMoves p) (hloss : IsMisereLoss q) : IsMisereWin p

  inductive IsMisereLoss : Pos → Prop where
    | mk {p : Pos} (hne : p ≠ []) (hall : ∀ q ∈ orientMoves p, IsMisereWin q) : IsMisereLoss p
end

/-- `ReachableIn k p q` holds iff `q` is reachable from `p` in exactly `k` legal moves. -/
inductive ReachableIn : Nat → Pos → Pos → Prop where
  | zero (p : Pos) : ReachableIn 0 p p
  | succ {k : Nat} {p r q : Pos} (hstep : r ∈ orientMoves p) (hrest : ReachableIn k r q) :
      ReachableIn (k + 1) p q

/-! ### Bottom-Up DAG Certificate Checkers & Soundness Theorems -/

def lookupCert {α : Type} (tbl : List (Pos × α)) (p : Pos) : Option α :=
  match tbl.find? (fun entry => entry.1 == p) with
  | some (_, v) => some v
  | none => none

/-- Bottom-up checker for a Sprague–Grundy nimber DAG certificate `tbl`.
Each entry `(p, v) :: rest` verifies its children strictly inside `rest`. -/
def checkNimberTable : List (Pos × Nat) → Bool
  | [] => true
  | (p, v) :: rest =>
    let ms := orientMoves p
    let avoidOk := ms.all fun q =>
      match lookupCert rest q with
      | some w => w != v
      | none => false
    let coverOk := (List.range v).all fun j =>
      ms.any fun q =>
        match lookupCert rest q with
        | some w => w == j
        | none => false
    avoidOk && coverOk && checkNimberTable rest

theorem checkNimberTable_sound :
    ∀ (tbl : List (Pos × Nat)), checkNimberTable tbl = true →
      ∀ p v, lookupCert tbl p = some v → HasNimber p v
  | [], _, p, v, h => by simp [lookupCert] at h
  | (p0, v0) :: rest, hchk, p, v, hlu => by
    simp only [checkNimberTable, Bool.and_eq_true] at hchk
    obtain ⟨⟨havoid, hcover⟩, hrest⟩ := hchk
    have ih := checkNimberTable_sound rest hrest
    have hp0 : HasNimber p0 v0 := by
      let f : Pos → Nat := fun q => (lookupCert rest q).getD 0
      let g : Nat → Pos := fun j =>
        ((orientMoves p0).find? (fun q => lookupCert rest q == some j)).getD []
      refine HasNimber.mk f g ?_ ?_ ?_ ?_
      · intro q hq
        have hall := List.all_eq_true.mp havoid q hq
        cases hq_lu : lookupCert rest q with
        | none => simp [hq_lu] at hall
        | some w =>
          simpa [f, hq_lu] using ih q w hq_lu
      · intro q hq
        have hall := List.all_eq_true.mp havoid q hq
        cases hq_lu : lookupCert rest q with
        | none => simp [hq_lu] at hall
        | some w =>
          simp only [hq_lu, bne_iff_ne, ne_eq] at hall
          simpa [f, hq_lu] using hall
      · intro j hj
        have hany := List.all_eq_true.mp hcover j (List.mem_range.mpr hj)
        obtain ⟨q, hq, hq_eq⟩ := List.any_eq_true.mp hany
        have hfind : ∃ q', (orientMoves p0).find? (fun q => lookupCert rest q == some j) = some q' := by
          cases hf : (orientMoves p0).find? (fun q => lookupCert rest q == some j) with
          | some q' => exact ⟨q', rfl⟩
          | none =>
            exfalso
            have hfalse := List.find?_eq_none.mp hf q hq
            cases hq_lu : lookupCert rest q with
            | none => simp [hq_lu] at hq_eq
            | some w =>
              simp only [hq_lu, beq_iff_eq] at hq_eq
              subst hq_eq
              simp [hq_lu] at hfalse
        obtain ⟨q', hq'⟩ := hfind
        simpa [g, hq'] using List.mem_of_find?_eq_some hq'
      · intro j hj
        have hany := List.all_eq_true.mp hcover j (List.mem_range.mpr hj)
        obtain ⟨q, hq, hq_eq⟩ := List.any_eq_true.mp hany
        have hfind : ∃ q', (orientMoves p0).find? (fun q => lookupCert rest q == some j) = some q' := by
          cases hf : (orientMoves p0).find? (fun q => lookupCert rest q == some j) with
          | some q' => exact ⟨q', rfl⟩
          | none =>
            exfalso
            have hfalse := List.find?_eq_none.mp hf q hq
            cases hq_lu : lookupCert rest q with
            | none => simp [hq_lu] at hq_eq
            | some w =>
              simp only [hq_lu, beq_iff_eq] at hq_eq
              subst hq_eq
              simp [hq_lu] at hfalse
        obtain ⟨q', hq'⟩ := hfind
        have hpred : (lookupCert rest q' == some j) = true :=
          List.find?_some (p := fun q => lookupCert rest q == some j) hq'
        have hlu' : lookupCert rest q' = some j := beq_iff_eq.mp hpred
        simpa [g, hq'] using ih q' j hlu'
    unfold lookupCert at hlu
    simp only [List.find?_cons] at hlu
    cases hpeq : (p0 == p) with
    | true =>
      simp only [hpeq] at hlu
      have hp_eq : p0 = p := beq_iff_eq.mp hpeq
      have hv_eq : v0 = v := Option.some.inj hlu
      subst hp_eq; subst hv_eq
      exact hp0
    | false =>
      simp only [hpeq] at hlu
      exact ih p v hlu

/-- Chunked bottom-up checker: verifies `pref` assuming `rest` is already verified. -/
def checkNimberChunk (pref rest : List (Pos × Nat)) : Bool :=
  match pref with
  | [] => true
  | (p, v) :: tail =>
    let fullRest := tail ++ rest
    let ms := orientMoves p
    let avoidOk := ms.all fun q =>
      match lookupCert fullRest q with
      | some w => w != v
      | none => false
    let coverOk := (List.range v).all fun j =>
      ms.any fun q =>
        match lookupCert fullRest q with
        | some w => w == j
        | none => false
    avoidOk && coverOk && checkNimberChunk tail rest

theorem checkNimberChunk_append (pref rest : List (Pos × Nat))
    (hp : checkNimberChunk pref rest = true) (hr : checkNimberTable rest = true) :
    checkNimberTable (pref ++ rest) = true := by
  induction pref with
  | nil => exact hr
  | cons hd tl ih =>
    rcases hd with ⟨p, v⟩
    simp only [checkNimberChunk, Bool.and_eq_true] at hp
    simp only [List.cons_append, checkNimberTable, Bool.and_eq_true]
    exact ⟨hp.1, ih hp.2⟩

/-- Bottom-up checker for a Misère W/L strategy DAG certificate `tbl`.
- `(p, true)` verifies `p = []` OR `∃ q ∈ orientMoves p` with `lookupCert rest q = some false`.
- `(p, false)` verifies `p ≠ []` AND `∀ q ∈ orientMoves p`, `lookupCert rest q = some true`. -/
def checkMisereTable : List (Pos × Bool) → Bool
  | [] => true
  | (p, true) :: rest =>
    let ok := p.isEmpty || (orientMoves p).any (fun q => lookupCert rest q == some false)
    ok && checkMisereTable rest
  | (p, false) :: rest =>
    let ok := (!p.isEmpty) && (orientMoves p).all (fun q => lookupCert rest q == some true)
    ok && checkMisereTable rest

theorem checkMisereTable_sound :
    ∀ (tbl : List (Pos × Bool)), checkMisereTable tbl = true →
      ∀ p b, lookupCert tbl p = some b →
        if b then IsMisereWin p else IsMisereLoss p
  | [], _, p, b, h => by simp [lookupCert] at h
  | (p0, true) :: rest, hchk, p, b, hlu => by
    simp only [checkMisereTable, Bool.and_eq_true] at hchk
    obtain ⟨hok, hrest⟩ := hchk
    have ih := checkMisereTable_sound rest hrest
    have hp0 : IsMisereWin p0 := by
      simp only [Bool.or_eq_true] at hok
      rcases hok with hemp | hany
      · cases p0 with
        | nil => exact IsMisereWin.empty
        | cons _ _ => simp at hemp
      · obtain ⟨q, hq, hqlu⟩ := List.any_eq_true.mp hany
        have hqlu' : lookupCert rest q = some false := beq_iff_eq.mp hqlu
        exact IsMisereWin.move hq (ih q false hqlu')
    unfold lookupCert at hlu
    simp only [List.find?_cons] at hlu
    cases hpeq : (p0 == p) with
    | true =>
      simp only [hpeq] at hlu
      have hp_eq : p0 = p := beq_iff_eq.mp hpeq
      have hb_eq : true = b := Option.some.inj hlu
      subst hp_eq; subst hb_eq
      exact hp0
    | false =>
      simp only [hpeq] at hlu
      exact ih p b hlu
  | (p0, false) :: rest, hchk, p, b, hlu => by
    simp only [checkMisereTable, Bool.and_eq_true] at hchk
    obtain ⟨⟨hne, hall⟩, hrest⟩ := hchk
    have ih := checkMisereTable_sound rest hrest
    have hp0 : IsMisereLoss p0 := by
      refine IsMisereLoss.mk ?_ ?_
      · intro hemp; subst hemp; simp at hne
      · intro q hq
        have hqlu : lookupCert rest q = some true := beq_iff_eq.mp (List.all_eq_true.mp hall q hq)
        exact ih q true hqlu
    unfold lookupCert at hlu
    simp only [List.find?_cons] at hlu
    cases hpeq : (p0 == p) with
    | true =>
      simp only [hpeq] at hlu
      have hp_eq : p0 = p := beq_iff_eq.mp hpeq
      have hb_eq : false = b := Option.some.inj hlu
      subst hp_eq; subst hb_eq
      exact hp0
    | false =>
      simp only [hpeq] at hlu
      exact ih p b hlu

/-! ### Theorem 5: Minimal Orientable Invariance Counterexamples & Depth-3 Reachability -/

/-- `L = 5` isolated nimber flip position `[(-3,), (-1,), (-1,)]` on `S²` (`T^0`). -/
def posL5_S : Pos := [(0, [[0], [2], [2]])]
/-- `L = 5` isolated nimber flip position `[(-3,), (-1,), (-1,)]` on `T¹`. -/
def posL5_T : Pos := [(1, [[0], [2], [2]])]

/-- `L = 6` isolated normal-play W/L flip `C_{2,1,2,1} = [(-2, -1, -2, -1)]` on `S²`. -/
def posC2121_S : Pos := [(0, [[1, 2, 1, 2]])]
/-- `L = 6` isolated normal-play W/L flip `C_{2,1,2,1} = [(-2, -1, -2, -1)]` on `T¹`. -/
def posC2121_T : Pos := [(1, [[1, 2, 1, 2]])]

/-- `L = 8` Misère orientable W/L flip `[(-2, -1, -2, -1)] + [(-1, -1)]` on `S²`. -/
def posMis8_S : Pos := [(0, [[1, 2, 1, 2]]), (0, [[2, 2]])]
/-- `L = 8` Misère orientable W/L flip `[(-2, -1, -2, -1)] + [(-1, -1)]` on `T¹`. -/
def posMis8_T : Pos := [(0, [[2, 2]]), (1, [[1, 2, 1, 2]])]

/-- Standard 3-spot starting position `Start_3` on `S²`. -/
def start3_S : Pos := [(0, [[0], [0], [0]])]
/-- Depth-3 reachable 2-region position `P* = ([(-2, 0, -2, 1)], [(0, 1)])` on `S²`. -/
def posPstar_S : Pos := [(0, [[1, 3, 1, 4]]), (0, [[3, 4]])]
/-- Depth-3 reachable 2-region position `P*` with a handle on its outer region (`T¹`). -/
def posPstar_T : Pos := [(0, [[3, 4]]), (1, [[1, 3, 1, 4]])]

private def certL5 : List (Pos × Nat) := [
  ([(1, [[0], [2], [2]])], 4),
  ([(1, [[1, 3, 3], [2]])], 3),
  ([(1, [[3, 3, 4, 5, 5, 4]])], 0),
  ([(0, [[3, 4]]), (1, [[2], [3, 4]])], 2),
  ([(0, [[3, 3, 4]]), (1, [[2], [4]])], 1),
  ([(0, [[2], [3, 4], [3, 4]])], 0),
  ([(0, [[2], [3, 4]]), (1, [[3, 4]])], 2),
  ([(1, [[0], [3, 3]])], 1),
  ([(1, [[1, 3, 3]])], 0),
  ([(0, [[3, 4], [3, 4]])], 1),
  ([(0, [[3, 4]]), (1, [[3, 4]])], 1),
  ([(0, [[3, 3], [4, 5], [4, 5]])], 0),
  ([(0, [[3, 3], [4, 5]]), (1, [[4, 5]])], 2),
  ([(0, [[3, 4]]), (1, [[2], [2], [3, 4]])], 3),
  ([(1, [[2], [2, 3, 3]])], 0),
  ([(1, [[3, 3, 4, 4]])], 1),
  ([(1, [[2], [2], [2]])], 0),
  ([(0, [[3, 4]]), (1, [[3, 4], [5, 5]])], 2),
  ([(1, [[2, 3, 3]])], 1),
  ([(1, [[2], [3, 3]])], 1),
  ([(0, [[2], [3]]), (1, [[2], [3]])], 1),
  ([(0, [[2], [2], [3], [3]])], 0),
  ([(0, [[3], [3], [4, 4]])], 1),
  ([(0, [[2], [3, 4]]), (1, [[2], [3, 4]])], 0),
  ([(1, [[2], [2]])], 1),
  ([(0, [[3, 4, 4]]), (1, [[2], [3]])], 1),
  ([(0, [[2], [3], [3]])], 1),
  ([(0, [[2], [3]]), (1, [[3, 4, 4]])], 1),
  ([(0, [[2], [2], [3, 4], [3, 4]])], 2),
  ([(0, [[3, 4], [3, 4], [5, 5]])], 0),
  ([(0, [[2], [3], [3, 4, 4]])], 0),
  ([(0, [[3], [3, 4, 4]])], 1),
  ([(0, [[2], [2], [3, 3]])], 0),
  ([(0, [[3, 3], [4, 4]])], 1),
  ([(0, [[2], [2], [3, 4]]), (1, [[3, 4]])], 3),
  ([(0, [[3, 4], [5, 5]]), (1, [[3, 4]])], 2),
  ([(0, [[0], [2], [2]])], 2),
  ([(0, [[2], [3, 4]]), (0, [[2], [3, 4]])], 0),
  ([(0, [[2], [3]]), (0, [[3, 4, 4]])], 1),
  ([(0, [[2], [2], [3, 4]]), (0, [[3, 4]])], 3),
  ([(0, [[2], [3]]), (0, [[2], [3]])], 1),
  ([(0, [[2], [2], [2]])], 0),
  ([(0, [[1, 3, 3], [2]])], 3),
  ([(0, [[3, 3, 4, 5, 5, 4]])], 0),
  ([(0, [[2], [3, 4]]), (0, [[3, 4]])], 2),
  ([(0, [[2], [3]]), (0, [[4, 4, 3]])], 1),
  ([(0, [[2], [2, 3, 3]])], 0),
  ([(0, [[3, 3, 4, 4]])], 1),
  ([(0, [[2], [2]])], 1),
  ([(0, [[0], [3, 3]])], 1),
  ([(0, [[3, 4]]), (0, [[3, 4], [5, 5]])], 2),
  ([(0, [[2], [3, 3]])], 1),
  ([(0, [[1, 3, 3]])], 0),
  ([(0, [[3, 4]]), (0, [[3, 4]])], 1),
  ([(0, [[2, 3, 3]])], 1),
  ([], 0)
]

private def certC2121 : List (Pos × Nat) := [
  ([(1, [[1, 2, 1, 2]])], 3),
  ([(1, [[1, 2, 2, 2]])], 4),
  ([(1, [[2, 2, 2, 2]])], 2),
  ([(0, [[3, 4]]), (1, [[1, 2, 4, 3]])], 2),
  ([(1, [[1, 2, 2]])], 1),
  ([(0, [[1, 3], [3]])], 0),
  ([(1, [[1, 2]])], 0),
  ([(0, [[3, 4]]), (1, [[2, 2, 3, 4]])], 3),
  ([(0, [[3, 4]]), (0, [[5, 6]]), (1, [[3, 4, 5, 6]])], 3),
  ([(1, [[2, 2, 2]])], 0),
  ([(0, [[3, 4]]), (1, [[2, 3, 4]])], 2),
  ([(0, [[3, 4]]), (0, [[3, 4, 5, 6], [5, 6]])], 3),
  ([(0, [[2, 3, 4, 5], [2, 5, 4, 3]])], 2),
  ([(0, [[3, 4, 5, 6, 5, 4, 3, 6]])], 1),
  ([(0, [[2, 3, 4, 5, 4, 3, 5]])], 3),
  ([(0, [[2, 3, 4, 5, 3, 4, 5]])], 3),
  ([(0, [[2, 3, 4, 2, 3, 4]])], 3),
  ([(0, [[2, 3, 4], [5, 4]]), (0, [[3, 5]])], 3),
  ([(0, [[2, 3, 4], [5]]), (0, [[3, 5, 4]])], 3),
  ([(0, [[2, 3, 4], [5]]), (0, [[3, 4, 5]])], 3),
  ([(0, [[2, 3, 4], [2, 4, 3]])], 3),
  ([(0, [[3, 4, 5, 4, 3, 5]])], 0),
  ([(0, [[2, 3, 4]]), (0, [[2, 4], [3]])], 0),
  ([(0, [[2, 3, 2, 4, 3, 4]])], 3),
  ([(0, [[2, 3], [4]]), (0, [[2, 3, 4]])], 0),
  ([(0, [[2, 3], [2, 4]]), (0, [[3, 4]])], 3),
  ([(0, [[2, 2, 3], [2, 3]])], 3),
  ([(0, [[2, 3, 4, 5]]), (1, [[2, 3, 4, 5]])], 1),
  ([(0, [[3, 4]]), (0, [[4, 5]]), (1, [[2, 3, 5]])], 0),
  ([(0, [[2, 3, 4]]), (1, [[2, 3, 4]])], 0),
  ([(0, [[2, 3, 4]]), (0, [[4, 5]]), (1, [[3, 5]])], 0),
  ([(0, [[2, 3, 4]]), (0, [[3, 5], [4, 5]])], 0),
  ([(0, [[2, 3, 4]]), (0, [[3, 5]]), (1, [[4, 5]])], 0),
  ([(0, [[2, 3]]), (1, [[2, 2, 3]])], 0),
  ([(0, [[2, 3]]), (0, [[3, 4]]), (1, [[2, 4]])], 2),
  ([(1, [[2, 2]])], 1),
  ([(0, [[2, 3]]), (0, [[2, 4], [3, 4]])], 0),
  ([(0, [[2, 3]]), (0, [[2, 4]]), (1, [[3, 4]])], 2),
  ([(0, [[2, 3]]), (0, [[2, 3, 4], [4]])], 0),
  ([(0, [[2, 2, 3]]), (1, [[2, 3]])], 0),
  ([(0, [[1, 3], [1, 3]])], 0),
  ([(0, [[3, 4, 5, 6, 3, 6, 5, 4]])], 1),
  ([(0, [[1, 3, 4, 4, 3]])], 1),
  ([(0, [[1, 3], [4]]), (0, [[3, 4]])], 3),
  ([(0, [[1, 3], [2, 3]])], 1),
  ([(0, [[3, 4, 5, 3, 5, 4]])], 0),
  ([(0, [[2, 3], [2, 3]])], 0),
  ([(0, [[1], [3, 4]]), (0, [[3, 4]])], 3),
  ([(0, [[1], [2]])], 0),
  ([(0, [[3, 3, 4, 4]])], 1),
  ([(0, [[1, 3]]), (1, [[1, 3]])], 1),
  ([(0, [[3, 4]]), (0, [[3, 4]]), (1, [[1]])], 0),
  ([(0, [[2, 3]]), (1, [[1, 3]])], 0),
  ([(1, [[1]])], 1),
  ([(0, [[1, 3]]), (1, [[2, 3]])], 0),
  ([(0, [[2, 3]]), (1, [[2, 3]])], 1),
  ([(0, [[1]]), (0, [[3, 4], [3, 4]])], 0),
  ([(0, [[1]]), (0, [[3, 4]]), (1, [[3, 4]])], 0),
  ([(0, [[1, 2, 3, 4], [4, 3]])], 2),
  ([(0, [[3, 4], [5, 6]]), (0, [[3, 4, 5, 6]])], 0),
  ([(0, [[3, 4]]), (0, [[3, 4, 5, 6], [6, 5]])], 3),
  ([(0, [[3, 4], [3, 4]])], 1),
  ([(0, [[2, 3, 4, 5, 3, 5, 4]])], 3),
  ([(0, [[3, 4]]), (0, [[3, 5, 4, 5]])], 2),
  ([(0, [[2, 3, 2, 3]])], 0),
  ([(0, [[2, 3, 4], [5]]), (0, [[5, 3, 4]])], 3),
  ([(0, [[2, 3, 4]]), (0, [[3, 4, 5], [5]])], 0),
  ([(0, [[2, 2, 3, 4], [3, 4]])], 3),
  ([(0, [[3, 4], [5]]), (0, [[3, 4, 5]])], 0),
  ([(0, [[2, 3, 4], [3, 4]])], 0),
  ([(0, [[3, 4, 3, 4]])], 1),
  ([(0, [[1, 3, 4, 3, 4]])], 1),
  ([(0, [[3, 4, 5]]), (0, [[3, 4, 5]])], 0),
  ([(0, [[2, 3, 4, 3, 4]])], 0),
  ([(0, [[1, 3, 4]]), (0, [[3], [4]])], 3),
  ([(0, [[1, 2, 3], [3]])], 1),
  ([(0, [[3, 4]]), (0, [[3, 4, 5], [5]])], 2),
  ([(0, [[3], [4, 5]]), (0, [[3, 4, 5]])], 0),
  ([(0, [[1, 2], [2]])], 3),
  ([(0, [[2], [2, 2]])], 0),
  ([(0, [[1, 2, 3, 4]]), (1, [[3, 4]])], 2),
  ([(0, [[3, 4]]), (0, [[3, 4, 5, 6]]), (1, [[6, 5]])], 3),
  ([(0, [[3, 4]]), (1, [[3, 4]])], 1),
  ([(0, [[2, 2, 3, 4]]), (1, [[3, 4]])], 3),
  ([(0, [[2, 3, 4]]), (1, [[3, 4]])], 2),
  ([(0, [[1, 2, 3, 2], [3]])], 4),
  ([(0, [[2, 3, 4, 5], [5]]), (0, [[4, 3]])], 3),
  ([(0, [[2, 3, 4, 5]]), (0, [[3, 4], [5]])], 3),
  ([(0, [[2, 3, 4, 5]]), (0, [[3], [4, 5]])], 3),
  ([(0, [[2], [3]]), (0, [[2, 3]])], 1),
  ([(0, [[2, 3, 2, 4]]), (0, [[3], [4]])], 2),
  ([(0, [[3], [4]]), (0, [[3, 5]]), (0, [[5, 4]])], 1),
  ([(0, [[2, 2, 3, 4, 4, 3]])], 3),
  ([(0, [[2, 3]]), (0, [[3, 4, 4]])], 1),
  ([(0, [[2, 2, 2, 3], [3]])], 3),
  ([(0, [[2, 3, 4]]), (0, [[3], [4]])], 2),
  ([(0, [[2, 3], [4]]), (0, [[4, 3]])], 2),
  ([(0, [[2, 2, 3], [3]])], 0),
  ([(0, [[3], [4]]), (0, [[3, 4]])], 1),
  ([(0, [[2, 3], [3]])], 1),
  ([(0, [[1, 3], [4]]), (0, [[4, 3]])], 3),
  ([(0, [[3, 4]]), (0, [[3, 5]]), (0, [[4], [5]])], 1),
  ([(0, [[2, 3, 4, 4, 3]])], 0),
  ([(0, [[2, 3], [4]]), (0, [[3, 4]])], 2),
  ([(0, [[2], [3, 4]]), (0, [[3, 4]])], 2),
  ([(0, [[2], [2]])], 1),
  ([(0, [[1, 3, 3]])], 0),
  ([(0, [[1, 3]]), (0, [[3, 4], [4]])], 0),
  ([(0, [[2, 3]]), (0, [[3, 4], [4]])], 1),
  ([(0, [[1, 2, 3, 3]])], 1),
  ([(0, [[3, 4]]), (0, [[3, 4, 5, 5]])], 2),
  ([(0, [[2, 2, 3, 3]])], 0),
  ([(0, [[2, 3, 3]])], 1),
  ([(0, [[1, 2, 1, 2]])], 0),
  ([(0, [[2, 3, 4, 5]]), (0, [[2, 3, 4, 5]])], 1),
  ([(0, [[2, 3, 4]]), (0, [[3, 5]]), (0, [[4, 5]])], 0),
  ([(0, [[2, 3]]), (0, [[2, 4]]), (0, [[3, 4]])], 2),
  ([(0, [[2, 2, 3]]), (0, [[2, 3]])], 0),
  ([(0, [[1, 3]]), (0, [[1, 3]])], 1),
  ([(0, [[1]]), (0, [[3, 4]]), (0, [[3, 4]])], 0),
  ([(0, [[1, 2, 3, 4]]), (0, [[3, 4]])], 2),
  ([(0, [[3, 4]]), (0, [[3, 4, 5, 6]]), (0, [[6, 5]])], 3),
  ([(0, [[1, 2, 2, 2]])], 4),
  ([(0, [[2, 3, 4]]), (0, [[2, 3, 4]])], 0),
  ([(0, [[2, 2, 3, 4]]), (0, [[3, 4]])], 3),
  ([(0, [[2, 2, 2, 2]])], 2),
  ([(0, [[1, 3]]), (0, [[2, 3]])], 0),
  ([(0, [[2, 3]]), (0, [[2, 3]])], 1),
  ([(0, [[1]])], 1),
  ([(0, [[1, 2, 2]])], 1),
  ([(0, [[2, 3, 4]]), (0, [[3, 4]])], 2),
  ([(0, [[2, 2, 2]])], 0),
  ([(0, [[1, 2]])], 0),
  ([(0, [[3, 4]]), (0, [[3, 4]])], 1),
  ([(0, [[2, 2]])], 1),
  ([], 0)
]

private def certPstar : List (Pos × Nat) := [
  ([(0, [[3, 4]]), (1, [[1, 3, 1, 4]])], 3),
  ([(1, [[1, 1]])], 1),
  ([(0, [[3, 4]]), (1, [[1, 3, 2, 4]])], 4),
  ([(0, [[3, 4]]), (1, [[2, 3, 2, 4]])], 3),
  ([(0, [[3, 4]]), (0, [[4, 5]]), (1, [[3, 5]])], 1),
  ([(0, [[3, 4]]), (0, [[3, 5], [4, 5]])], 2),
  ([(0, [[3, 4]]), (0, [[3, 5]]), (1, [[4, 5]])], 1),
  ([(0, [[3, 4]]), (0, [[4, 5, 6]]), (1, [[3, 5, 6]])], 0),
  ([(0, [[3, 4]]), (0, [[3, 5, 6], [4, 6, 5]])], 3),
  ([(0, [[3, 4]]), (0, [[3, 5, 6]]), (1, [[4, 5, 6]])], 0),
  ([(0, [[3, 4]]), (1, [[1, 2, 4, 3]])], 2),
  ([(1, [[1, 2, 2]])], 1),
  ([(1, [[1, 2]])], 0),
  ([(0, [[3, 4]]), (1, [[2, 2, 3, 4]])], 3),
  ([(0, [[3, 4]]), (0, [[5, 6]]), (1, [[3, 4, 5, 6]])], 3),
  ([(1, [[2, 2, 2]])], 0),
  ([(0, [[3, 4]]), (1, [[2, 3, 4]])], 2),
  ([(0, [[3, 4]]), (0, [[3, 4, 5, 6], [5, 6]])], 3),
  ([(0, [[3, 4]]), (0, [[4, 5, 6, 7]]), (1, [[3, 5, 6, 7]])], 1),
  ([(0, [[3, 4]]), (0, [[4, 5]]), (0, [[5, 6]]), (1, [[3, 6]])], 0),
  ([(0, [[3, 4]]), (0, [[3, 5, 6], [6]]), (0, [[4, 5]])], 0),
  ([(0, [[3, 4]]), (0, [[3, 5]]), (0, [[4, 6]]), (1, [[6, 5]])], 0),
  ([(0, [[3, 4]]), (0, [[3, 5, 6, 7], [4, 7, 6, 5]])], 2),
  ([(0, [[3, 4, 5, 6, 5, 4, 3, 6]])], 1),
  ([(0, [[3, 4, 5], [3, 5, 4]])], 0),
  ([(0, [[3, 4]]), (0, [[3, 5, 6, 5, 4, 6]])], 3),
  ([(0, [[3, 4]]), (0, [[3, 5, 6, 4, 5, 6]])], 3),
  ([(0, [[3, 4]]), (0, [[3, 5, 6]]), (0, [[4, 6], [5]])], 0),
  ([(0, [[3, 4]]), (0, [[3, 5, 6]]), (0, [[4, 5], [6]])], 0),
  ([(0, [[3, 4]]), (0, [[3, 5, 4, 6, 5, 6]])], 3),
  ([(0, [[3, 4]]), (0, [[3, 5], [6, 5]]), (0, [[4, 6]])], 0),
  ([(0, [[3, 4]]), (0, [[3, 5], [6]]), (0, [[4, 6, 5]])], 0),
  ([(0, [[3, 4]]), (0, [[3, 5], [6]]), (0, [[4, 5, 6]])], 0),
  ([(0, [[3, 4]]), (0, [[3, 5], [4, 6]]), (0, [[6, 5]])], 3),
  ([(0, [[3, 4]]), (0, [[3, 5], [4, 6]]), (0, [[5, 6]])], 3),
  ([(0, [[2, 3, 4, 5, 4, 3, 5]])], 3),
  ([(0, [[2, 3, 4, 5, 3, 4, 5]])], 3),
  ([(0, [[2, 3, 4], [5, 4]]), (0, [[5, 3]])], 3),
  ([(0, [[2, 3, 4], [5, 4]]), (0, [[3, 5]])], 3),
  ([(0, [[2, 3, 4], [5]]), (0, [[3, 5, 4]])], 3),
  ([(0, [[2, 3, 4], [5]]), (0, [[3, 4, 5]])], 3),
  ([(0, [[2, 3, 4], [2, 4, 3]])], 3),
  ([(0, [[3, 4, 5, 4, 3, 5]])], 0),
  ([(0, [[3, 4]]), (0, [[3, 5, 6, 7]]), (1, [[4, 5, 6, 7]])], 1),
  ([(0, [[3, 4, 5]]), (1, [[3, 4, 5]])], 0),
  ([(0, [[3, 4]]), (0, [[4, 5]]), (1, [[2, 3, 5]])], 0),
  ([(0, [[3, 4]]), (0, [[3, 5]]), (1, [[2, 4, 5]])], 0),
  ([(0, [[3, 4]]), (0, [[3, 5]]), (0, [[5, 6]]), (1, [[4, 6]])], 0),
  ([(0, [[3, 4]]), (0, [[3, 5]]), (0, [[4, 6], [5, 6]])], 0),
  ([(0, [[3, 4]]), (0, [[3, 5]]), (0, [[4, 6]]), (1, [[5, 6]])], 0),
  ([(0, [[3, 4]]), (0, [[3, 5]]), (0, [[4, 5, 6], [6]])], 0),
  ([(0, [[2, 3, 4]]), (1, [[2, 3, 4]])], 0),
  ([(1, [[2, 2]])], 1),
  ([(0, [[2, 3, 4]]), (0, [[4, 5]]), (1, [[3, 5]])], 0),
  ([(0, [[2, 3, 4]]), (0, [[3, 5], [4, 5]])], 0),
  ([(0, [[2, 3, 4]]), (0, [[3, 5]]), (1, [[4, 5]])], 0),
  ([(0, [[1, 3, 4, 5], [4]]), (0, [[3, 5]])], 4),
  ([(0, [[3, 4]]), (0, [[3, 5, 4, 6]]), (0, [[5], [6]])], 2),
  ([(0, [[3, 4]]), (0, [[3, 4, 5, 6, 6, 5]])], 3),
  ([(0, [[2, 3, 4, 5], [4]]), (0, [[3, 5]])], 3),
  ([(0, [[1, 3], [3]])], 0),
  ([(0, [[1, 3], [1, 3]])], 0),
  ([(0, [[3, 4, 5, 6, 3, 6, 5, 4]])], 1),
  ([(0, [[1, 3, 4, 4, 3]])], 1),
  ([(0, [[1, 3], [4]]), (0, [[3, 4]])], 3),
  ([(0, [[1, 3], [2, 3]])], 1),
  ([(0, [[3, 4, 5, 3, 5, 4]])], 0),
  ([(0, [[2, 3], [2, 3]])], 0),
  ([(0, [[1], [3, 4]]), (0, [[3, 4]])], 3),
  ([(0, [[1], [2]])], 0),
  ([(0, [[3, 3, 4, 4]])], 1),
  ([(0, [[1, 3]]), (1, [[1, 3]])], 1),
  ([(0, [[3, 4]]), (0, [[3, 4]]), (1, [[1]])], 0),
  ([(0, [[2, 3]]), (1, [[1, 3]])], 0),
  ([(1, [[1]])], 1),
  ([(0, [[1, 3]]), (1, [[2, 3]])], 0),
  ([(0, [[2, 3]]), (1, [[2, 3]])], 1),
  ([(0, [[1]]), (0, [[3, 4], [3, 4]])], 0),
  ([(0, [[1]]), (0, [[3, 4]]), (1, [[3, 4]])], 0),
  ([(0, [[1, 2, 3, 4], [4, 3]])], 2),
  ([(0, [[3, 4], [5, 6]]), (0, [[3, 4, 5, 6]])], 0),
  ([(0, [[3, 4]]), (0, [[3, 4, 5, 6], [6, 5]])], 3),
  ([(0, [[3, 4], [3, 4]])], 1),
  ([(0, [[2, 3, 4, 5, 3, 5, 4]])], 3),
  ([(0, [[3, 4]]), (0, [[3, 5, 4, 5]])], 2),
  ([(0, [[2, 3, 2, 3]])], 0),
  ([(0, [[2, 3, 4, 5], [5]]), (0, [[4, 3]])], 3),
  ([(0, [[2, 3, 4, 5]]), (0, [[3, 4], [5]])], 3),
  ([(0, [[2, 3, 4, 5]]), (0, [[3], [4, 5]])], 3),
  ([(0, [[3], [4]]), (0, [[3, 5]]), (0, [[5, 4]])], 1),
  ([(0, [[2, 3, 4], [5]]), (0, [[5, 3, 4]])], 3),
  ([(0, [[2, 3, 4]]), (0, [[3, 4, 5], [5]])], 0),
  ([(0, [[2, 3]]), (0, [[3, 4, 4]])], 1),
  ([(0, [[2, 2, 3, 4], [3, 4]])], 3),
  ([(0, [[3, 4], [5]]), (0, [[3, 4, 5]])], 0),
  ([(0, [[2, 3, 4], [3, 4]])], 0),
  ([(0, [[3, 4, 3, 4]])], 1),
  ([(0, [[2, 3], [4]]), (0, [[4, 3]])], 2),
  ([(0, [[1, 3, 4, 3, 4]])], 1),
  ([(0, [[2, 3, 4, 3, 4]])], 0),
  ([(0, [[1, 3, 4]]), (0, [[3], [4]])], 3),
  ([(0, [[1, 3], [4]]), (0, [[4, 3]])], 3),
  ([(0, [[3, 4]]), (0, [[3, 5]]), (0, [[4], [5]])], 1),
  ([(0, [[2, 3], [4]]), (0, [[3, 4]])], 2),
  ([(0, [[1, 3]]), (0, [[3, 4], [4]])], 0),
  ([(0, [[2, 3]]), (0, [[3, 4], [4]])], 1),
  ([(0, [[1, 2, 3, 3]])], 1),
  ([(0, [[3, 4]]), (0, [[3, 4, 5, 5]])], 2),
  ([(0, [[2, 2, 3, 3]])], 0),
  ([(0, [[1, 2, 3], [3]])], 1),
  ([(0, [[3, 4]]), (0, [[3, 4, 5], [5]])], 2),
  ([(0, [[3], [4, 5]]), (0, [[3, 4, 5]])], 0),
  ([(0, [[2, 3, 4]]), (0, [[3], [4]])], 2),
  ([(0, [[2, 2, 3], [3]])], 0),
  ([(0, [[3], [4]]), (0, [[3, 4]])], 1),
  ([(0, [[2, 3], [3]])], 1),
  ([(0, [[1, 2], [2]])], 3),
  ([(0, [[2, 3, 4, 4, 3]])], 0),
  ([(0, [[2], [3, 4]]), (0, [[3, 4]])], 2),
  ([(0, [[2], [3]]), (0, [[2, 3]])], 1),
  ([(0, [[2], [2, 2]])], 0),
  ([(0, [[2], [2]])], 1),
  ([(0, [[1, 3, 3]])], 0),
  ([(0, [[2, 3, 3]])], 1),
  ([(0, [[1, 2, 3, 4]]), (1, [[3, 4]])], 2),
  ([(0, [[3, 4]]), (0, [[3, 4, 5, 6]]), (1, [[6, 5]])], 3),
  ([(0, [[3, 4]]), (1, [[3, 4]])], 1),
  ([(0, [[2, 2, 3, 4]]), (1, [[3, 4]])], 3),
  ([(0, [[2, 3, 4]]), (1, [[3, 4]])], 2),
  ([(0, [[1, 3, 1, 4]]), (0, [[3, 4]])], 0),
  ([(0, [[3, 4]]), (0, [[3, 5, 6, 7]]), (0, [[4, 5, 6, 7]])], 1),
  ([(0, [[3, 4]]), (0, [[3, 5]]), (0, [[4, 6]]), (0, [[6, 5]])], 0),
  ([(0, [[3, 4]]), (0, [[3, 5]]), (0, [[4, 6]]), (0, [[5, 6]])], 0),
  ([(0, [[2, 3, 4]]), (0, [[3, 5]]), (0, [[4, 5]])], 0),
  ([(0, [[1, 3, 2, 4]]), (0, [[3, 4]])], 4),
  ([(0, [[3, 4]]), (0, [[3, 5, 6]]), (0, [[4, 5, 6]])], 0),
  ([(0, [[2, 3, 2, 4]]), (0, [[3, 4]])], 2),
  ([(0, [[3, 4]]), (0, [[3, 5]]), (0, [[4, 5]])], 1),
  ([(0, [[1, 3]]), (0, [[1, 3]])], 1),
  ([(0, [[1]]), (0, [[3, 4]]), (0, [[3, 4]])], 0),
  ([(0, [[1, 2, 3, 4]]), (0, [[3, 4]])], 2),
  ([(0, [[3, 4]]), (0, [[3, 4, 5, 6]]), (0, [[6, 5]])], 3),
  ([(0, [[2, 3, 4]]), (0, [[2, 3, 4]])], 0),
  ([(0, [[2, 2, 3, 4]]), (0, [[3, 4]])], 3),
  ([(0, [[1, 3]]), (0, [[2, 3]])], 0),
  ([(0, [[2, 3]]), (0, [[2, 3]])], 1),
  ([(0, [[1]])], 1),
  ([(0, [[1, 2, 2]])], 1),
  ([(0, [[2, 3, 4]]), (0, [[3, 4]])], 2),
  ([(0, [[2, 2, 2]])], 0),
  ([(0, [[1, 1]])], 1),
  ([(0, [[3, 4, 5]]), (0, [[3, 4, 5]])], 0),
  ([(0, [[1, 2]])], 0),
  ([(0, [[3, 4]]), (0, [[3, 4]])], 1),
  ([(0, [[2, 2]])], 1),
  ([], 0)
]

private def certMis8_S : List (Pos × Bool) := [
  ([(0, [[1, 2, 1, 2]]), (0, [[2, 2]])], false),
  ([(0, [[2, 2]]), (0, [[2, 3, 4, 5]]), (0, [[2, 3, 4, 5]])], true),
  ([(0, [[2, 2]]), (0, [[2, 2, 3]]), (0, [[2, 3]])], false),
  ([(0, [[2, 2, 3]]), (0, [[2, 3]])], true),
  ([(0, [[1, 3]]), (0, [[1, 3]]), (0, [[2, 2]])], true),
  ([(0, [[1]]), (0, [[2, 2]]), (0, [[3, 4]]), (0, [[3, 4]])], false),
  ([(0, [[1, 2, 3, 4]]), (0, [[2, 2]]), (0, [[3, 4]])], true),
  ([(0, [[1, 2]]), (0, [[2, 2]])], false),
  ([(0, [[2, 2]]), (0, [[2, 2]])], true),
  ([(0, [[1, 2]])], true),
  ([(0, [[1, 2, 2, 2]]), (0, [[2, 2]])], true),
  ([(0, [[1, 3]]), (0, [[2, 2]]), (0, [[2, 3]])], false),
  ([(0, [[2, 2]]), (0, [[3, 4]]), (0, [[3, 4]])], true),
  ([(0, [[2, 2]]), (0, [[2, 3]]), (0, [[2, 3]])], true),
  ([(0, [[2, 2]])], false),
  ([(0, [[1]]), (0, [[2, 2]])], true),
  ([(0, [[1, 2, 1, 2]])], true),
  ([(0, [[1, 3]]), (0, [[1, 3]])], false),
  ([(0, [[1, 3]]), (0, [[2, 3]])], true),
  ([(0, [[1]]), (0, [[3, 4]]), (0, [[3, 4]])], true),
  ([(0, [[1]])], false),
  ([], true)
]

private def certMis8_T : List (Pos × Bool) := [
  ([(0, [[2, 2]]), (1, [[1, 2, 1, 2]])], true),
  ([(0, [[1, 3], [1, 3]]), (0, [[2, 2]])], false),
  ([(0, [[2, 2]]), (0, [[3, 4, 5, 6, 3, 6, 5, 4]])], true),
  ([(0, [[2, 2]]), (0, [[2, 3, 4, 3, 4]])], false),
  ([(0, [[2, 3, 4, 3, 4]])], true),
  ([(0, [[1, 3, 4, 4, 3]]), (0, [[2, 2]])], true),
  ([(0, [[1, 2]]), (0, [[2, 2]])], false),
  ([(0, [[2, 2]]), (0, [[2, 2]])], true),
  ([(0, [[1, 2]])], true),
  ([(0, [[1, 3], [4]]), (0, [[2, 2]]), (0, [[3, 4]])], true),
  ([(0, [[1, 3, 3]]), (0, [[2, 2]])], false),
  ([(0, [[2, 2]]), (0, [[3, 4]]), (0, [[3, 4]])], true),
  ([(0, [[2, 2]]), (0, [[2, 3, 3]])], true),
  ([(0, [[1, 3], [2, 3]]), (0, [[2, 2]])], true),
  ([(0, [[1, 3], [1, 3]])], true),
  ([(0, [[1, 3], [2, 3]])], false),
  ([(0, [[3, 4, 5, 3, 5, 4]])], true),
  ([(0, [[2, 3, 4, 4, 3]])], true),
  ([(0, [[2, 3], [4]]), (0, [[3, 4]])], true),
  ([(0, [[2, 3], [2, 3]])], true),
  ([(0, [[2], [3, 4]]), (0, [[3, 4]])], true),
  ([(0, [[1, 3, 3]])], true),
  ([(0, [[2, 3, 3]])], false),
  ([(0, [[1], [3, 4]]), (0, [[2, 2]]), (0, [[3, 4]])], true),
  ([(0, [[1], [2]]), (0, [[2, 2]])], false),
  ([(0, [[2, 2]]), (0, [[3, 3, 4, 4]])], true),
  ([(0, [[2, 2]])], false),
  ([(0, [[2], [2]]), (0, [[2, 2]])], true),
  ([(0, [[1], [2]])], true),
  ([(0, [[2], [2]])], false),
  ([], true)
]


private theorem certL5_ok : checkNimberTable certL5 = true := by decide

private theorem certC2121_c4 : checkNimberTable (certC2121.drop 96) = true := by decide
private theorem certC2121_c3 : checkNimberChunk ((certC2121.drop 64).take 32) (certC2121.drop 96) = true := by decide
private theorem certC2121_c2 : checkNimberChunk ((certC2121.drop 32).take 32) (certC2121.drop 64) = true := by decide
private theorem certC2121_c1c : checkNimberChunk ((certC2121.drop 20).take 12) (certC2121.drop 32) = true := by decide
private theorem certC2121_c1b : checkNimberChunk ((certC2121.drop 10).take 10) (certC2121.drop 20) = true := by decide
private theorem certC2121_c1a : checkNimberChunk (certC2121.take 10) (certC2121.drop 10) = true := by decide

private theorem certC2121_ok : checkNimberTable certC2121 = true := by
  have e3 : (certC2121.drop 64).take 32 ++ certC2121.drop 96 = certC2121.drop 64 := by decide
  have h3 : checkNimberTable (certC2121.drop 64) = true := e3 ▸ checkNimberChunk_append _ _ certC2121_c3 certC2121_c4
  have e2 : (certC2121.drop 32).take 32 ++ certC2121.drop 64 = certC2121.drop 32 := by decide
  have h2 : checkNimberTable (certC2121.drop 32) = true := e2 ▸ checkNimberChunk_append _ _ certC2121_c2 h3
  have e1c : (certC2121.drop 20).take 12 ++ certC2121.drop 32 = certC2121.drop 20 := by decide
  have h1c : checkNimberTable (certC2121.drop 20) = true := e1c ▸ checkNimberChunk_append _ _ certC2121_c1c h2
  have e1b : (certC2121.drop 10).take 10 ++ certC2121.drop 20 = certC2121.drop 10 := by decide
  have h1b : checkNimberTable (certC2121.drop 10) = true := e1b ▸ checkNimberChunk_append _ _ certC2121_c1b h1c
  have e1a : certC2121.take 10 ++ certC2121.drop 10 = certC2121 := by decide
  exact e1a ▸ checkNimberChunk_append _ _ certC2121_c1a h1b

private theorem certPstar_c5 : checkNimberTable (certPstar.drop 120) = true := by decide
private theorem certPstar_c4 : checkNimberChunk ((certPstar.drop 90).take 30) (certPstar.drop 120) = true := by decide
private theorem certPstar_c3 : checkNimberChunk ((certPstar.drop 60).take 30) (certPstar.drop 90) = true := by decide
private theorem certPstar_c2 : checkNimberChunk ((certPstar.drop 30).take 30) (certPstar.drop 60) = true := by decide
private theorem certPstar_c1c : checkNimberChunk ((certPstar.drop 20).take 10) (certPstar.drop 30) = true := by decide
private theorem certPstar_c1b : checkNimberChunk ((certPstar.drop 10).take 10) (certPstar.drop 20) = true := by decide
private theorem certPstar_c1a : checkNimberChunk (certPstar.take 10) (certPstar.drop 10) = true := by decide

private theorem certPstar_ok : checkNimberTable certPstar = true := by
  have e4 : (certPstar.drop 90).take 30 ++ certPstar.drop 120 = certPstar.drop 90 := by decide
  have h4 : checkNimberTable (certPstar.drop 90) = true := e4 ▸ checkNimberChunk_append _ _ certPstar_c4 certPstar_c5
  have e3 : (certPstar.drop 60).take 30 ++ certPstar.drop 90 = certPstar.drop 60 := by decide
  have h3 : checkNimberTable (certPstar.drop 60) = true := e3 ▸ checkNimberChunk_append _ _ certPstar_c3 h4
  have e2 : (certPstar.drop 30).take 30 ++ certPstar.drop 60 = certPstar.drop 30 := by decide
  have h2 : checkNimberTable (certPstar.drop 30) = true := e2 ▸ checkNimberChunk_append _ _ certPstar_c2 h3
  have e1c : (certPstar.drop 20).take 10 ++ certPstar.drop 30 = certPstar.drop 20 := by decide
  have h1c : checkNimberTable (certPstar.drop 20) = true := e1c ▸ checkNimberChunk_append _ _ certPstar_c1c h2
  have e1b : (certPstar.drop 10).take 10 ++ certPstar.drop 20 = certPstar.drop 10 := by decide
  have h1b : checkNimberTable (certPstar.drop 10) = true := e1b ▸ checkNimberChunk_append _ _ certPstar_c1b h1c
  have e1a : certPstar.take 10 ++ certPstar.drop 10 = certPstar := by decide
  exact e1a ▸ checkNimberChunk_append _ _ certPstar_c1a h1b

private theorem certMis8_S_ok : checkMisereTable certMis8_S = true := by decide
private theorem certMis8_T_ok : checkMisereTable certMis8_T = true := by decide

/-- **Theorem 5.1 (Minimal Isolated Nimber Flip, `L = 5`):**
`[(-3,), (-1,), (-1,)]` has Sprague–Grundy nimber `2` on `S²` and `4` on `T¹` (`2 ≠ 4`). -/
theorem thm5_minimal_isolated_nimber_flip :
    HasNimber posL5_S 2 ∧ HasNimber posL5_T 4 :=
  ⟨checkNimberTable_sound certL5 certL5_ok posL5_S 2 (by decide),
   checkNimberTable_sound certL5 certL5_ok posL5_T 4 (by decide)⟩

/-- **Theorem 5.2 (Minimal Isolated Normal-Play W/L Flip, `L = 6`):**
`C_{2,1,2,1} = [(-2, -1, -2, -1)]` is a P-position (`G = 0`) on `S²` and an N-position
(`G = 3`) on `T¹`. -/
theorem thm5_minimal_isolated_wl_flip :
    HasNimber posC2121_S 0 ∧ HasNimber posC2121_T 3 :=
  ⟨checkNimberTable_sound certC2121 certC2121_ok posC2121_S 0 (by decide),
   checkNimberTable_sound certC2121 certC2121_ok posC2121_T 3 (by decide)⟩

/-- **Theorem 5.3 (Minimal Misère Orientable W/L Flip, `L = 8`):**
`[(-2, -1, -2, -1)] + [(-1, -1)]` flips from Misère **L** (second player wins) on `S²` to
Misère **W** (first player wins) on `T¹`. -/
theorem thm5_minimal_misere_wl_flip :
    IsMisereLoss posMis8_S ∧ IsMisereWin posMis8_T :=
  ⟨checkMisereTable_sound certMis8_S certMis8_S_ok posMis8_S false (by decide),
   checkMisereTable_sound certMis8_T certMis8_T_ok posMis8_T true (by decide)⟩

/-- **Theorem 5.4 (Depth-3 Reachability from `Start_3`):**
Within 3 planar moves from `Start_3`, play reaches `P* = ([(-2, 0, -2, 1)], [(0, 1)])`,
whose normal-play outcome flips from P (`G_S = 0`) to N (`G_T = 3`) when its outer region
carries a handle. -/
theorem thm5_depth3_reachability_start3 :
    ReachableIn 3 start3_S posPstar_S ∧
    HasNimber posPstar_S 0 ∧ HasNimber posPstar_T 3 := by
  let m1 : Pos := [(0, [[0], [1, 3, 1, 3]])]
  let m2 : Pos := [(0, [[1, 3, 4, 5, 1, 5, 4, 3]])]
  have h1 : m1 ∈ orientMoves start3_S := by decide
  have h2 : m2 ∈ orientMoves m1 := by decide
  have h3 : posPstar_S ∈ orientMoves m2 := by decide
  exact ⟨ReachableIn.succ h1 (ReachableIn.succ h2 (ReachableIn.succ h3 (ReachableIn.zero _))),
    checkNimberTable_sound certPstar certPstar_ok posPstar_S 0 (by decide),
    checkNimberTable_sound certPstar certPstar_ok posPstar_T 3 (by decide)⟩

end Sprouts.SurfaceCounterexamples
