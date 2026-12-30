module
public import CyclicBase
public import Foundations
public import Stage01
public import Stage03

@[expose] public section

-- Burnside253/IncomingMirror
section
-- SPDX-License-Identifier: GPL-3.0-only



/-!
# Reflection and bit relabeling with the incoming-period test

Both the advancing clock and the choice between a central and a
Thue–Morse threshold use the label through which the walk arrived.
This label, as well as the outgoing label, must travel with the walk.
-/
namespace Burnside253.Incoming
open Descending Adaptive

variable {A B : Chain} {f : ℕ → ℕ} {x : State} {m d s : Bool} {i : ℕ} {n : ℤ}

theorem mirror_clock (h : Mirror A B f x m) (hi : live B i) (d : Bool) (j : ℕ) :
    phase (atSite B i d) j = phase (atSite A (f i) (swap m d)) j ∧
    tick (atSite B i d) = tick (atSite A (f i) (swap m d)) := by
  have inc : (atSite B i d).a = (atSite A (f i) (swap m d)).a := by
    change (entry B (next i (!d))).p = (entry A (next (f i) (!(swap m d)))).p
    rw [h.periods,h.order i hi,swap_not]
  have out : (atSite B i d).t.q = (atSite A (f i) (swap m d)).t.q := by
    change (entry B (next i d)).p = (entry A (next (f i) (swap m d))).p
    rw [h.periods,h.order i hi]
  have eq : (atSite B i d).t.p = (atSite A (f i) (swap m d)).t.p := h.periods i
  unfold phase tick
  rw [inc,out,eq]
  exact ⟨rfl,rfl⟩

theorem mirror_pass (h : Mirror A B f x m) (hi : live B i) (d : Bool)
    (n : ℤ) (v s b : Bool) :
    (atSite B i d).calc.pass n v s b =
      (atSite A (f i) (swap m d)).calc.pass n v (swap (x i) s) (swap (x (next i d)) b) := by
  have inc : (atSite B i d).a = (atSite A (f i) (swap m d)).a := by
    change (entry B (next i (!d))).p = (entry A (next (f i) (!(swap m d)))).p
    rw [h.periods,h.order i hi,swap_not]
  have eq : (atSite B i d).t.p = (atSite A (f i) (swap m d)).t.p := h.periods i
  simp only [Cell.calc,inc,eq]
  split
  · apply Bool.eq_iff_iff.mpr
    rw [Site.pass_iff,Site.pass_iff]
    have ep : (paySite B i d).p = (paySite A (f i) (swap m d)).p := h.periods i
    simp only [Site.R,Site.H,Site.level,mixed,atSite,ep,h.pay_words hi,swap_not]
    cases e : x (next i (!d)) <;>
      simp only [swap,Bool.false_eq_true,Bool.not_true,Bool.not_false,↓reduceIte,add_comm]
  · exact h.pay_pass hi d n v s b

theorem mirror_cons (h : Mirror A B f x m) (hi : live B i) (d : Bool) (n : ℤ) (j : ℕ)
    (z : Bool) {u v : List Cell}
    (ih : ∀ k s, request n u k s = request n v k (swap (x (next i d)) s)) :
    request n (atSite B i d :: u) j z =
      request n (atSite A (f i) (swap m d) :: v) j (swap (x i) z) := by
  obtain ⟨ph,tk⟩ := mirror_clock h hi d j
  have pass (b : Bool) :
      (atSite B i d).calc.pass n (phase (atSite B i d) j) z b =
      (atSite A (f i) (swap m d)).calc.pass n (phase (atSite A (f i) (swap m d)) j)
        (swap (x i) z) (swap (x (next i d)) b) := by
    rw [ph]
    exact mirror_pass h hi d n _ _ _
  rw [request,request,pass,pass,tk,ih]
  cases e : x (next i d) <;>
    cases eu : (atSite A (f i) (swap m d)).calc.pass n (phase (atSite A (f i) (swap m d)) j)
      (swap (x i) z) false <;>
    cases ev : (atSite A (f i) (swap m d)).calc.pass n (phase (atSite A (f i) (swap m d)) j)
      (swap (x i) z) true <;> simp [swap,eu,ev] at *

private theorem empty {A : Chain} {i : ℕ} (hn : ¬live A i) (d : Bool) :
    walk A i d = [] := by
  unfold walk
  cases room A i d <;> simp [routeCells,hn]

/-- All phases, all starting labels, both directions. The assertion
does not depend on the cost bounds or a restriction on n. -/
theorem mirror_request (h : Mirror A B f x m) (i : ℕ) (d : Bool) (n : ℤ) (j : ℕ) (s : Bool) :
    request n (walk B i d) j s =
      request n (walk A (f i) (swap m d)) j (swap (x i) s) := by
  suffices aux : ∀ k i j s, room B i d < k →
      request n (walk B i d) j s =
        request n (walk A (f i) (swap m d)) j (swap (x i) s) from
    aux (room B i d+1) i j s (by omega)
  intro k
  induction k with
  | zero => intros; omega
  | succ k ih =>
    intro a j z len
    by_cases ha : live B a
    · have hb := (h.places a).mp ha
      have smaller : room B (next a d) d < k := by
        unfold live at ha
        cases d <;> simp [room,next] at len ⊢ <;> omega
      rw [walk_eq ha d,walk_eq hb]
      apply mirror_cons h ha
      intro r s'
      rw [← h.order a ha]
      exact ih _ _ _ smaller
    · rw [empty ha,empty (mt (h.places a).mpr ha)]
      rfl

theorem mirror_allowed (h : Mirror A B f x m) (hi : live B i)
    (ih : ∀ j, live B j → (entry B i).p < (entry B j).p →
      solve B n j = swap (x j) (solve A n (f j))) (d b : Bool) :
    allow B n (solve B n) i d b =
      allow A n (solve A n) (f i) (swap m d) (swap (Mirror.mask B x i d) b) := by
  by_cases hs : silent B i d
  · simp [Mirror.mask,allow,hs,(h.silent_iff hi d).mp hs]
  have nots := mt (h.silent_iff hi d).mpr hs
  have hv : live B (next i d) := by by_contra no; exact hs (Or.inl no)
  simp only [Mirror.mask,allow,hs,nots,↓reduceIte]
  rw [← h.order _ hi,h.periods,h.periods]
  split
  · next gt =>
    rw [ih _ hv (by rw [h.periods,h.periods]; exact gt)]
    cases x (next i d) <;> cases b <;> cases solve A n (f (next i d)) <;> decide
  · exact mirror_request h _ _ _ _ _

def raw_achieves (A : Chain) (n : ℤ) (i : ℕ) (d s : Bool) :=
  optimal (site A i d) (allow A n (solve A n) i (!d)) (allow A n (solve A n) i d) s

instance (A : Chain) (n : ℤ) (i : ℕ) (d s : Bool) :
    Decidable (raw_achieves A n i d s) := by unfold raw_achieves; infer_instance

theorem raw_transpose (A : Chain) (n : ℤ) (i : ℕ) (d s : Bool) :
    raw_achieves A n i d s ↔ raw_achieves A n i true s := by
  cases d
  · constructor
    · rintro ⟨l,b,hl,hb,lo⟩
      exact ⟨b,l,hb,hl,fun u hu v hv y => lo v hv u hu y⟩
    · rintro ⟨l,b,hl,hb,lo⟩
      exact ⟨b,l,hb,hl,fun u hu v hv y => lo v hv u hu y⟩
  · rfl

theorem mirror_raw_lower (h : Mirror A B f x m) (hi : live B i) (g : Valid B n)
    (ih : ∀ j, live B j → (entry B i).p < (entry B j).p →
      solve B n j = swap (x j) (solve A n (f j))) (s : Bool) :
    raw_achieves B n i true s ↔ raw_achieves A n (f i) true (swap (x i) s) := by
  rw [← raw_transpose A n (f i) (swap m true)]
  unfold raw_achieves optimal
  simp only [mirror_allowed h hi ih,h.costs hi g.toGood,← swap_not]
  constructor
  · rintro ⟨l,b,hl,hb,low⟩
    refine ⟨_,_,hl,hb,?_⟩
    intro a ha c hc y
    have p := low (swap (Mirror.mask B x i (!true)) a) (by simpa only [swap_swap] using ha)
      (swap (Mirror.mask B x i true) c) (by simpa only [swap_swap] using hc) (swap (x i) y)
    simpa only [swap_swap] using p
  · rintro ⟨l,b,hl,hb,low⟩
    refine ⟨swap (Mirror.mask B x i (!true)) l,swap (Mirror.mask B x i true) b,
      by simpa only [swap_swap] using hl,by simpa only [swap_swap] using hb,?_⟩
    intro a ha c hc y
    simp only [swap_swap]
    exact low _ ha _ hc _

def achieves (A : Chain) (n : ℤ) (i : ℕ) (d s : Bool) :=
  optimal (paySite A i d) (allow A n (solve A n) i (!d)) (allow A n (solve A n) i d) s

instance (A : Chain) (n : ℤ) (i : ℕ) (d s : Bool) :
    Decidable (achieves A n i d s) := by unfold achieves; infer_instance

theorem transpose (A : Chain) (n : ℤ) (i : ℕ) (d s : Bool) :
    achieves A n i d s ↔ achieves A n i true s := by
  cases d
  · constructor
    · rintro ⟨l,b,hl,hb,lo⟩
      refine ⟨b,l,hb,hl,?_⟩
      intro u hu v hv y
      rw [pay_flip _ _ _ b,pay_flip _ _ _ u]
      exact lo v hv u hu y
    · rintro ⟨l,b,hl,hb,lo⟩
      refine ⟨b,l,hb,hl,?_⟩
      intro u hu v hv y
      rw [pay_flip _ _ _ b,pay_flip _ _ _ u]
      exact lo v hv u hu y
  · rfl

def fav (A : Chain) (n : ℤ) (i : ℕ) :=
  basis A i (allow A n (solve A n) i false) (allow A n (solve A n) i true)

theorem selected (hi : live A i) (n : ℤ) :
    solve A n i = if achieves A n i true (fav A n i) then fav A n i else !(fav A n i) := by
  calc
    _ = step A n (solve A n) i := solve_eq A n i
    _ = _ := by unfold step; simp only [hi,↓reduceIte]; rfl

theorem mirror_lower (h : Mirror A B f x m) (hi : live B i) (g : Valid B n)
    (ih : ∀ j, live B j → (entry B i).p < (entry B j).p →
      solve B n j = swap (x j) (solve A n (f j))) (s : Bool) :
    achieves B n i true s ↔ achieves A n (f i) true (swap (x i) s) := by
  rw [← transpose A n (f i) (swap m true)]
  unfold achieves optimal
  simp only [mirror_allowed h hi ih,h.pay_costs hi g.toGood,← swap_not]
  constructor
  · rintro ⟨l,b,hl,hb,low⟩
    refine ⟨_,_,hl,hb,?_⟩
    intro a ha c hc y
    have p := low (swap (Mirror.mask B x i (!true)) a) (by simpa only [swap_swap] using ha)
      (swap (Mirror.mask B x i true) c) (by simpa only [swap_swap] using hc) (swap (x i) y)
    simpa only [swap_swap] using p
  · rintro ⟨l,b,hl,hb,low⟩
    refine ⟨swap (Mirror.mask B x i (!true)) l,swap (Mirror.mask B x i true) b,
      by simpa only [swap_swap] using hl,by simpa only [swap_swap] using hb,?_⟩
    intro a ha c hc y
    simp only [swap_swap]
    exact low _ ha _ hc _

theorem Valid.optimal_bit (g : Valid A n) (hi : live A i) :
    achieves A n i true (solve A n i) := by
  obtain ⟨l,b,h⟩ := g.best hi
  unfold Best at h
  exact ⟨l,b,h.left,h.right,h.low⟩

/-- Word geometry only has to transport tie priorities in heads whose
two minima agree. Strict comparisons transport without this input. -/
theorem mirror_transport (h : Mirror A B f x m) (ga : Valid A n) (gb : Valid B n)
    (tie : ∀ i, live B i →
      (∀ j, live B j → (entry B i).p < (entry B j).p →
        solve B n j = swap (x j) (solve A n (f j))) →
      (∀ z, achieves B n i true z) →
      fav B n i = swap (x i) (fav A n (f i))) :
    ∀ i, live B i → solve B n i = swap (x i) (solve A n (f i)) := by
  apply descending (A:=B) (P:=fun i => solve B n i = swap (x i) (solve A n (f i)))
  intro i hi ih
  have ha := (h.places i).mp hi
  have trans := mirror_lower h hi gb ih
  have yes := gb.optimal_bit hi
  have alt : achieves B n i true (swap (x i) (solve A n (f i))) := by
    rw [trans,swap_swap]
    exact ga.optimal_bit ha
  by_contra no
  have both : ∀ z, achieves B n i true z := by
    intro z
    have cases2 : z = solve B n i ∨ z = swap (x i) (solve A n (f i)) := by
      revert no
      generalize solve B n i = a
      generalize swap (x i) (solve A n (f i)) = b
      cases a <;> cases b <;> cases z <;> decide
    exact cases2.elim (fun e => e.symm ▸ yes) (fun e => e.symm ▸ alt)
  have t := tie i hi ih both
  have ao : achieves A n (f i) true (fav A n (f i)) := by
    have := (trans (fav B n i)).mp (both _)
    rwa [t,swap_swap] at this
  apply no
  rw [selected hi,selected ha]
  simp only [both,ao,↓reduceIte,t]

/-- Fully local conjugacy criterion for the finite selector. -/
theorem mirror_local_transport (h : Mirror A B f x m) (ga : Valid A n) (gb : Valid B n)
    (tie : Tie A B f x m) :
    ∀ i, live B i → solve B n i = swap (x i) (solve A n (f i)) := by
  apply mirror_transport h ga gb
  intro i hi ih _
  have pref {C : Chain} (v : Valid C n) (j : ℕ) : raw_achieves C n j true (fav C n j) := by
    obtain ⟨a,b,u⟩ := pick_minimum (site C j true)
      (v.nonempty (solve C n) j false) (v.nonempty (solve C n) j true)
      ((entry C j).tie _ _)
    exact ⟨a,b,u.left,u.right,u.low⟩
  by_contra ne
  have tr := mirror_raw_lower h hi gb ih
  have both : ∀ z, raw_achieves B n i true z := by
    intro z
    by_cases e : z = fav B n i
    · rw [e];exact pref gb _
    have eq : z = swap (x i) (fav A n (f i)) := by
      generalize fav B n i = b at *
      generalize swap (x i) (fav A n (f i)) = a at *
      cases z <;> cases b <;> cases a <;> simp_all
    rw [eq,tr,swap_swap]
    exact pref ga _
  have ba (z) := (tr z).mp (both z)
  have ba' : ∀ z, raw_achieves A n (f i) true z := by
    intro z
    simpa only [swap_swap] using ba (swap (x i) z)
  have changeSet (d : Bool) :
      (fun b => allow B n (solve B n) i d (swap (Mirror.mask B x i d) b)) =
      allow A n (solve A n) (f i) (swap m d) := by
    funext b
    rw [mirror_allowed h hi ih,swap_swap]
  have ht := tie i hi (allow B n (solve B n) i false)
    (allow B n (solve B n) i true) both
  dsimp only at ht
  rw [changeSet,changeSet] at ht
  apply ne
  have eq {C : Chain} (j : ℕ) (both : ∀ z, raw_achieves C n j true z) :
      fav C n j = (entry C j).tie (allow C n (solve C n) j false) (allow C n (solve C n) j true) :=
    ite_eq_left (both _)
  rw [eq i both,eq (f i) ba']
  cases m <;> exact ht

/-- Reversal of the finite chain preserves the selected bit at the
corresponding position. No assumption on how ties are broken, provided
the priority rule itself is reflected as in reflectEntry. -/
theorem Valid.reflect_solve (g : Valid A n) (i : ℕ) :
    solve (reflect A) n i = solve A n (revIndex A i) := by
  by_cases hi : live (reflect A) i
  · have ht : Tie A (reflect A) (revIndex A) (fun _ => false) true := by
      intro j _ L R _
      rw [reflect_entry]
      simp [reflectEntry,Mirror.mask]
    exact mirror_local_transport (reflect_mirror A) g ⟨g.toGood.reflect_good⟩ ht _ hi
  · rw [outside hi,outside (mt (reflect_live _ _).mpr hi)]

/-- A simultaneous XOR at all sites. On the right is precisely the
local table action induced by changing the bit labels. -/
theorem xor_chain (g : Valid A n) (len : B.length = A.length)
    (period : ∀ j, live B j → (entry B j).p = (entry A j).p)
    (table : ∀ j, live B j → ∀ l s b,
      (entry B j).F l s b =
        (entry A j).F (swap (x (j-1)) l) (swap (x j) s) (swap (x (j+1)) b))
    (boost : ∀ j, live B j → (entry B j).bonus = (entry A j).bonus)
    (tag : ∀ j, live B j → ∀ l s b,
      (entry B j).tag l s b =
        (entry A j).tag (swap (x (j-1)) l) (swap (x j) s) (swap (x (j+1)) b))
    (tie : Tie A B id x false) (hi : live B i) :
    solve B n i = swap (x i) (solve A n i) := by
  have mirror : Mirror A B id x false := by
    constructor
    · intro j; simp [live,len]
    · intros; rfl
    · intro j
      by_cases hj : live B j
      · exact period j hj
      · have ha : ¬ live A j := by simpa [live,len] using hj
        simp [entry,hj,ha]
    · intro j hj d l s b
      cases d
      · exact table j hj b s l
      · exact table j hj l s b
    · intro j hj d l s b
      cases d
      · exact tag j hj b s l
      · exact tag j hj l s b
    · exact boost
  exact mirror_local_transport mirror g ⟨mirror.good g.toGood⟩ tie i hi

/-- A concrete change of labels. The priority sees sets in the old
coordinates, including the unaltered dummy bit on each silent side. -/
def relabelEntry (A : Chain) (x : State) (i : ℕ) : Entry where
  p := (entry A i).p
  F l z b := (entry A i).F (swap (x (i-1)) l) (swap (x i) z) (swap (x (i+1)) b)
  bonus := (entry A i).bonus
  tag l z b := (entry A i).tag (swap (x (i-1)) l) (swap (x i) z) (swap (x (i+1)) b)
  tie L R := swap (x i) ((entry A i).tie
    (fun b => L (swap (Mirror.mask A x i false) b))
    (fun b => R (swap (Mirror.mask A x i true) b)))

def relabel (A : Chain) (x : State) : Chain :=
  List.ofFn fun i : Fin A.length => relabelEntry A x (i.val+1)

@[simp] theorem relabel_length (A : Chain) (x : State) : (relabel A x).length = A.length := by
  simp [relabel]

theorem relabel_entry (hi : live (relabel A x) i) :
    entry (relabel A x) i = relabelEntry A x i := by
  rw [entry,dite_eq_left hi]
  have pos := hi.1
  simp [relabel,Nat.sub_add_cancel pos]

theorem relabel_mirror (A : Chain) (x : State) : Mirror A (relabel A x) id x false := by
  constructor
  · intro i; simp [live]
  · intros; rfl
  · intro i
    by_cases hi : live (relabel A x) i
    · rw [relabel_entry hi]; rfl
    · have hn : ¬ live A i := by simpa [live] using hi
      simp [entry,hi,hn]
  · intro i hi d l s b
    unfold site
    rw [relabel_entry hi]
    cases d <;> rfl

  · intro i hi d l s b
    unfold orientedTag
    rw [relabel_entry hi]
    cases d <;> rfl

  · intro i hi; rw [relabel_entry hi];rfl

theorem relabel_tie (A : Chain) (x : State) : Tie A (relabel A x) id x false := by
  intro i hi L R _
  rw [relabel_entry hi]
  have hs (d : Bool) : silent (relabel A x) i d ↔ silent A i d :=
    (relabel_mirror A x).silent_iff hi d
  simp [relabelEntry,Mirror.mask,hs]

theorem Valid.relabel (g : Valid A n) (x : State) :
    Valid (Incoming.relabel A x) n :=
  ⟨(relabel_mirror A x).good g.toGood⟩

/-- For a transported priority there is no remaining tie hypothesis. -/
theorem Valid.relabel_solve (g : Valid A n) (x : State) (hi : live A i) :
    solve (Incoming.relabel A x) n i = swap (x i) (solve A n i) :=
  mirror_local_transport (relabel_mirror A x) g (g.relabel x) (relabel_tie A x)
    i ((relabel_mirror A x).places i |>.mpr hi)

end Burnside253.Incoming
end

-- Burnside253/Closed
section
-- SPDX-License-Identifier: GPL-3.0-only



namespace Burnside253.Windows
open BurnsideOdd Burnside253.Geometry
variable {α : Type} {x y : Line α} {w b L M R : List α} {s t B : Nat}
  {D : Roots α} {C : RankCtx α}

def Closed (D : Roots α) (w : List α) (s t : ℕ) : Prop :=
  ∀ {y : Line α} {l r : ℕ}, D.family.current y → Reads w y l r →
    l ≤ s → t ≤ r → l = s ∧ t = r

theorem Closed.of_clean (hx : D.family.current x) (h : Run w x s t)
    {a : ℕ} (l : s ≤ a) (r : a+10*x.p ≤ t) (good : x.clean a) : Closed D w s t := by
  intro y u v hy q L R
  have eq : x = y := by
    by_contra ne
    have mt := h.common q (l:=a) (r:=a+10*x.p) l (by omega) r (by omega)
    apply mt.no_clean_left hx hy ne le_rfl _ good
    omega
  subst y
  constructor
  · by_contra! bad
    exact h.left (s-1) (by omega) (q.at_pos _ (by omega) (by omega))
  · by_contra! bad
    exact h.right (q.at_pos _ (by omega) (by omega))

theorem Closed.of_long (hx : D.family.current x) (h : Run w x s t)
    (long : s + 11*x.p ≤ t) : Closed D w s t := by
  obtain ⟨a,l,r,c⟩ := x.exists_clean_at s
  exact Closed.of_clean hx h l (by omega) c

theorem Closed.of_maxOcc (eqRoots : D.set = C.Root)
    (occ : C.MaxOcc L M R) : Closed D (L++M++R) L.length (L.length+M.length) := by
  rintro _ l r ⟨y,hy,i,rfl⟩ read le ge
  let U := L.drop l
  let V := R.take (r-(L.length+M.length))
  let P := L.take l
  let Q := R.drop (r-(L.length+M.length))
  have e : L = P++U := (List.take_append_drop ..).symm
  have f : R = V++Q := (List.take_append_drop ..).symm
  have fr : FracPower y (U++M++V) := by
    apply (frac_iff (D.primitive _ hy) P _ Q).mpr
    have a : P.length = l := by simp [P,Nat.min_eq_left le]
    have bd := read.bound
    simp only [List.length_append] at bd
    have b : P.length+(U++M++V).length = r := by
      simp only [a,U,V,List.length_append,List.length_take,List.length_drop]
      omega
    refine ⟨i,?_⟩
    rw [b,a,show P++(U++M++V)++Q = L++M++R by rw [e,f];simp only [List.append_assoc]]
    exact read
  obtain ⟨a,b⟩ := occ.2 U V P Q e f ⟨y,eqRoots ▸ hy,fr⟩
  have z := congrArg List.length a
  have z' := congrArg List.length b
  have := read.bound
  simp only [U,V,List.length_append,List.length_nil,List.length_take,List.length_drop] at *
  omega

theorem maxOcc_of_closed (eqRoots : D.set = C.Root) (hx : D.family.current x)
    (run : Run (L++M++R) x L.length (L.length+M.length))
    (closed : Closed D (L++M++R) L.length (L.length+M.length)) : C.MaxOcc L M R := by
  constructor
  · obtain ⟨b,hb,r,rfl⟩ := hx
    exact ⟨b,eqRoots ▸ hb,(frac_iff (D.primitive _ hb) L M R).mpr ⟨r,run.toReads⟩⟩
  rintro u v L₀ R₀ he hf ⟨c,hc,fc⟩
  rw [← eqRoots] at hc
  obtain ⟨r,read⟩ := (frac_iff (D.primitive _ hc) L₀ (u++M++v) R₀).mp fc
  let y := lineOf c (D.primitive _ hc) r
  have hy : D.family.current y := ⟨c,hc,r,rfl⟩
  rw [show L₀++(u++M++v)++R₀ = L++M++R by rw [he,hf]; simp only [List.append_assoc],
      List.length_append,List.length_append] at read
  have hL : L.length = L₀.length+u.length := by rw [he,List.length_append]
  obtain ⟨l,t⟩ := closed hy read (by omega) (by omega)
  exact ⟨List.eq_nil_of_length_eq_zero (by omega),List.eq_nil_of_length_eq_zero (by omega)⟩

theorem split_closed (eqRoots : D.set = C.Root) (hx : D.family.current x)
    (run : Run w x s (s+B)) (closed : Closed D w s (s+B)) :
    ∃ L M R b, w = L++M++R ∧ L.length = s ∧ M.length = B ∧
      b ∈ C.Root ∧ b.length = x.p ∧ FracPower b M ∧ C.MaxOcc L M R := by
  let L := w.take s
  let M := (w.drop s).take B
  let R := (w.drop s).drop B
  have hw : w = L++M++R := by
    unfold L M R
    rw [List.append_assoc,List.take_append_drop,List.take_append_drop]
  have hlen := run.bound
  have left : L.length = s := by unfold L; rw [List.length_take]; omega
  have middle : M.length = B := by unfold M; rw [List.length_take,List.length_drop]; omega
  have run' : Run (L++M++R) x L.length (L.length+M.length) := by rw [← hw,left,middle]; exact run
  have maxOcc := maxOcc_of_closed eqRoots hx run' (by rw [←hw,left,middle];exact closed)
  obtain ⟨b,hb,r,rfl⟩ := hx
  exact ⟨L,M,R,b,hw,left,middle,eqRoots ▸ hb,rfl,
    (frac_iff (D.primitive _ hb) L M R).mpr ⟨r,run'.toReads⟩,maxOcc⟩

end Burnside253.Windows
end

-- Burnside253/First/Vertices
section
-- SPDX-License-Identifier: GPL-3.0-only




/-! Positions and two fixed blocks in the actual tower. -/
namespace Burnside253.Geometry

open BurnsideOdd
variable {m n τ δ i : ℕ} {R : ℕ∞} (T : TowerFull m n τ δ R) (hi : (i : ℕ∞) ≤ R)
include hi

theorem no_equal_later_prefix {w : Wd m} (hw : w ∈ T.Can i) {a b : ℕ}
    (hab : a < b) (hb : b ≤ w.length) :
    T.can i (w.take a) ≠ T.can i (w.take b) := by
  intro he
  let u := (w.take b).drop a
  have hu : w.take a ++ u = w.take b := by
    have h := List.take_append_drop a (w.take b)
    rw [List.take_take, Nat.min_eq_left (by omega)] at h
    exact h
  have hsub : u <:+: w :=
    ⟨w.take a, w.drop b, by rw [hu, List.take_append_drop]⟩
  have hne : u ≠ [] := by
    intro hz
    have := congrArg List.length hu
    rw [hz, List.length_append, List.length_take, List.length_take, List.length_nil] at this
    omega
  apply T.ih9 i hi w u hw hsub hne
  have h := (T.ih8 i hi _ _).mpr he
  rw [← hu, ← FreeGroup.mul_mk, inv_mul_cancel_left] at h
  exact h

theorem canonical_simple {w : Wd m} (hw : w ∈ T.Can i) : Simple (T.can i) w := by
  intro a b ha hb he
  rcases lt_trichotomy a b with h | h | h
  · exact (no_equal_later_prefix T hi hw h hb he).elim
  · exact h
  · exact (no_equal_later_prefix T hi hw h ha he.symm).elim

/-- One block to which IH 11 applies. -/
def Marker (T : TowerFull m n τ δ R) (i : ℕ) (X : Wd m) : Prop :=
  ∃ a : Wd m, Primitive a ∧ CycRed a ∧
    (∀ j, j ≤ i → (List.replicate n a).flatten ∉ T.Rel j) ∧
    X = (List.replicate τ a).flatten

theorem splice_marker {X L₁ R₁ L₂ R₂ : Wd m} (hX : Marker T i X)
    (h₁ : L₁ ++ X ++ R₁ ∈ T.Can i) (h₂ : L₂ ++ X ++ R₂ ∈ T.Can i) :
    L₁ ++ X ++ R₂ ∈ T.Can i := by
  obtain ⟨a,hp,hc,hr,rfl⟩ := hX
  exact T.ih11 i hi a _ _ _ _ hp hc hr h₁ h₂ τ le_rfl

theorem fixed_prefix {X L₁ R₁ L₂ R₂ : Wd m} (hX : Marker T i X)
    (h₁ : L₁ ++ X ++ R₁ ∈ T.Can i) (h₂ : L₂ ++ X ++ R₂ ∈ T.Can i)
    (hL : T.can i L₁ = T.can i L₂) : L₁ = L₂ := by
  have he : T.can i (L₁ ++ X ++ R₂) = T.can i (L₂ ++ X ++ R₂) := by
    rw [List.append_assoc, List.append_assoc, ← T.toTower.can_append_left hi,
        hL, T.toTower.can_append_left hi]
  rw [T.ih6 i hi _ (splice_marker T hi hX h₁ h₂), T.ih6 i hi _ h₂] at he
  exact List.append_cancel_right (List.append_cancel_right he)

/-- Uniqueness of the literal middle in sb:unique. Neither middle is
assumed canonical. An equality of classes alone suffices between markers. -/
theorem fixed_middle {X Y L₁ M₁ R₁ L₂ M₂ R₂ : Wd m} (hX : Marker T i X) (hY : Marker T i Y)
    (h₁ : L₁ ++ X ++ M₁ ++ Y ++ R₁ ∈ T.Can i)
    (h₂ : L₂ ++ X ++ M₂ ++ Y ++ R₂ ∈ T.Can i)
    (hM : T.can i M₁ = T.can i M₂) : M₁ = M₂ := by
  have h₃ : L₁ ++ X ++ M₂ ++ Y ++ R₂ ∈ T.Can i := by
    have hx₁ : L₁ ++ X ++ (M₁ ++ Y ++ R₁) ∈ T.Can i := by
      simpa only [List.append_assoc] using h₁
    have hx₂ : L₂ ++ X ++ (M₂ ++ Y ++ R₂) ∈ T.Can i := by
      simpa only [List.append_assoc] using h₂
    simpa only [List.append_assoc] using splice_marker T hi hX hx₁ hx₂
  have hc : T.can i (L₁ ++ X ++ M₁) = T.can i (L₁ ++ X ++ M₂) := by
    rw [← T.toTower.can_append_right hi, hM, T.toTower.can_append_right hi]
  exact List.append_cancel_left (fixed_prefix T hi hY h₁ h₃ hc)

end Burnside253.Geometry
end

-- Burnside253/First/Canonical
section
-- Adapted in December 2026 from the Burnside367 rank-one construction. GPL-3.0-only.
/-
SPDX-License-Identifier: GPL-3.0-only
The relator definition, relSpec_of and relN_eq are adapted from
Mariia Matveeva, BurnsideOdd/RankR.lean, commit
45336ab361e6a1723b88e46ee911ce49f8bb3781.
-/


namespace Burnside253.Stage
open BurnsideOdd BurnsideOdd.Ind
variable {m n τ k : ℕ}

def relDef (T : TowerFull m n τ 0 ((0 : ℕ) : ℕ∞)) : Set (Wd m) :=
  {w | ∃ x : Wd m, w = (List.replicate n x).flatten ∧ w ∈ T.toTower.Cycl 0 ∧ x.length = 1}

theorem relSpec_of (T : TowerFull m n τ 0 ((0 : ℕ) : ℕ∞)) (D : RankData m)
    (hD : D.Rel = relDef T) : (setData T D).toTower.RelSpecAt (0 + 1) := by
  have hcyc : (setData T D).toTower.Cycl 0 = T.toTower.Cycl 0 :=
    (setData_extends T D).cycl_eq (Nat.lt_succ_self 0)
  refine ⟨fun _ => ?_, fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
  show (setData T D).Rel (0 + 1) = _
  rw [setData_rel_succ, hD, relDef, hcyc]

end Burnside253.Stage
end

-- Burnside253/First/Action
section
-- Adapted in December 2026 from the Burnside367 rank-one construction. GPL-3.0-only.
/- SPDX-License-Identifier: GPL-3.0-only -/



namespace Burnside253.First
open BurnsideOdd
variable {m n : ℕ}
local notation "Lettr" => Fin m × Bool

theorem push_good (c : Lettr) {X : Wd m} (h : NF n (c :: X)) :
    push n c X = c :: X := by
  cases X with
  | nil => rfl
  | cons d X =>
    have hne : d ≠ li c := by
      rintro rfl
      have e := (FreeGroup.isReduced_cons_cons.mp h.1).1 rfl
      simp at e
    have hp : ¬ List.replicate (n / 2) c <+: d :: X := by
      rintro ⟨t,ht⟩
      have := h.2 c (n / 2 + 1) ⟨[],t, by rw [List.replicate_succ]; simp [ht]⟩
      omega
    rw [push, ite_eq_right hne, ite_eq_right hp]

theorem can1_fix {X : Wd m} (h : NF n X) : can1 n X = X := by
  induction X with
  | nil => rfl
  | cons c X ih =>
    rw [can1_cons, ih (h.infix (List.suffix_cons c X).isInfix), push_good c h]

theorem push_full (hn : 3 ≤ n) (c : Lettr) (X : Wd m) :
    push n c (List.replicate (n/2) c ++ X) = List.replicate (n/2) (li c) ++ X := by
  obtain ⟨j,hj⟩ : ∃ j, n/2 = j+1 := ⟨n/2-1, by omega⟩
  rw [hj,List.replicate_succ, List.cons_append,push,ite_eq_right (Ne.symm (li_ne c)), hj]
  rw [← List.cons_append, ← List.replicate_succ, ite_eq_left (List.prefix_append _ _)]
  simp

theorem push_undo (hn : 3 ≤ n) (c : Lettr) {X : Wd m} (h : NF n X) :
    push n (li c) (push n c X) = X := by
  cases X with
  | nil => simp [push,li_li]
  | cons d X =>
    by_cases e : d = li c
    · subst d
      rw [show push n c (li c :: X) = X by rw [push, ite_eq_left rfl]]
      exact push_good _ h
    by_cases p : List.replicate (n/2) c <+: d :: X
    · obtain ⟨t,ht⟩ := p
      rw [← ht, push_full hn, push_full hn, li_li]
    rw [show push n c (d :: X) = c :: d :: X by rw [push, ite_eq_right e, ite_eq_right p]]
    rw [push,li_li,ite_eq_left rfl]

theorem iter_direct (c : Lettr) {X : Wd m} (j : ℕ)
    (h : NF n (List.replicate j c ++ X)) :
    (push n c)^[j] X = List.replicate j c ++ X := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [List.replicate_succ, List.cons_append] at h ⊢
    rw [Function.iterate_succ_apply',ih (h.infix (List.suffix_cons _ _).isInfix), push_good c h]

theorem iter_cancel (c : Lettr) (X : Wd m) (j : ℕ) :
    (push n c)^[j] (List.replicate j (li c) ++ X) = X := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply,List.replicate_succ,List.cons_append,push,ite_eq_left rfl,ih]

theorem iter_other (hn : 3 ≤ n) (ho : n % 2 = 1) (c : Lettr) {X : Wd m}
    (h : NF n X) (hhead : ∀ b ∈ X.head?, c.1 ≠ b.1) :
    (push n c)^[n] X = X := by
  have e : NF n (List.replicate (n/2) c ++ X) := by
    refine NF.append (nf_rep c (by omega)) h ?_
    intro a ha b hb
    rw [eq_of_mem_rep (List.mem_of_getLast? ha)]
    exact hhead _ hb
  have eq : n/2 + (n/2 + 1) = n := by omega
  have q := Function.iterate_add_apply (push n c) (n/2) (n/2 + 1) X
  rw [eq, Function.iterate_succ_apply', iter_direct c _ e, push_full hn, iter_cancel] at q
  exact q

theorem iter_all (hn : 3 ≤ n) (ho : n % 2 = 1) (c : Lettr) {X : Wd m}
    (h : NF n X) : (push n c)^[n] X = X := by
  induction X with
  | nil => exact iter_other hn ho c h (by simp)
  | cons d X ih =>
    have hx := h.infix (List.suffix_cons d X).isInfix
    have ihx := ih hx
    by_cases e : d = c
    · subst d
      have comm := (Function.iterate_succ_apply (push n c) n X).symm.trans
        (Function.iterate_succ_apply' (push n c) n X)
      rw [ihx,push_good c h] at comm
      exact comm
    by_cases f : d = li c
    · subst d
      have hp : push n c (li c :: X) = X := by rw [push, ite_eq_left rfl]
      have key : (push n c)^[n-1] X = li c :: X := by
        have hh : push n c ((push n c)^[n-1] X) = X := by
          rw [← Function.iterate_succ_apply' (push n c) (n-1) X, show (n-1).succ = n by omega,ihx]
        have hf (i : ℕ) : NF n ((push n c)^[i] X) := by
          induction i with
          | zero => exact hx
          | succ i hi => rw [Function.iterate_succ_apply']; exact nf_push hn ho c hi
        have eq := push_undo hn c (hf (n-1))
        rw [hh,push_good _ h] at eq
        exact eq.symm
      have eq := Function.iterate_succ_apply (push n c) (n-1) (li c :: X)
      rw [show (n-1).succ = n by omega,hp,key] at eq
      exact eq
    apply iter_other hn ho c h
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq]
    rintro b rfl he
    apply f
    apply Prod.ext (show d.1 = (li c).1 from he.symm)
    have hne : d.2 ≠ c.2 := fun hb => e (Prod.ext he.symm hb)
    change d.2 = !c.2
    revert hne
    cases d.2 <;> cases c.2 <;> decide

end Burnside253.First

namespace Burnside253.First
open BurnsideOdd BurnsideOdd.Ind Burnside253.Stage
variable {m n τ : ℕ}
local notation "Lettr" => Fin m × Bool

abbrev State (m n : ℕ) := {X : Wd m // NF n X}
variable (hn : 3 ≤ n) (ho : n % 2 = 1)

noncomputable def perm (c : Lettr) : Equiv.Perm (State m n) where
  toFun X := ⟨push n c X.val, nf_push hn ho c X.property⟩
  invFun X := ⟨push n (li c) X.val, nf_push hn ho (li c) X.property⟩
  left_inv X := Subtype.ext (push_undo hn c X.property)
  right_inv X := Subtype.ext (by simpa only [li_li] using push_undo hn (li c) X.property)

noncomputable def action : FreeGroup (Fin m) →* Equiv.Perm (State m n) :=
  FreeGroup.lift (fun i => perm hn ho (i,true))

theorem letter (c : Lettr) (X : State m n) :
    (action hn ho (FreeGroup.mk [c]) X).val = push n c X.val := by
  rw [action,FreeGroup.lift_mk,List.map_singleton,List.prod_singleton]
  obtain ⟨i,b⟩ := c
  cases b <;> rfl

theorem action_rep (c : Lettr) (j : ℕ) (X : State m n) :
    (action hn ho (FreeGroup.mk (List.replicate j c)) X).val = (push n c)^[j] X.val := by
  induction j with
  | zero =>
    rw [List.replicate_zero, show FreeGroup.mk ([] : Wd m) = 1 from rfl, map_one]
    rfl
  | succ j ih =>
    rw [List.replicate_succ,show c :: List.replicate j c = [c] ++ List.replicate j c from rfl,
      ← FreeGroup.mul_mk,map_mul, Equiv.Perm.mul_apply,letter,ih,Function.iterate_succ_apply']

theorem triv_rep (c : Lettr) :
    action hn ho (FreeGroup.mk (List.replicate n c)) = 1 := by
  apply Equiv.ext
  intro X
  exact Subtype.ext ((action_rep hn ho c n X).trans (iter_all hn ho c X.property))

def blank (h : 3 ≤ n) : State m n := ⟨[],nf_nil (lt_of_lt_of_le (by decide : 0 < 3) h)⟩

theorem eval_nil (w : Wd m) :
    (action hn ho (FreeGroup.mk w) (blank hn)).val = can1 n w := by
  induction w with
  | nil => rw [show FreeGroup.mk ([] : Wd m) = 1 from rfl, map_one]; rfl
  | cons c W ih =>
    rw [can1_cons,show c :: W = [c] ++ W from rfl,
      ← FreeGroup.mul_mk, map_mul, Equiv.Perm.mul_apply,letter,ih]

variable (T : TowerFull m n τ 0 ((0 : ℕ) : ℕ∞))
noncomputable def base : RankData m where
  Rel := relDef T
  Can := {w | NF n w}
  can := can1 n
  dec := T.dec 0

theorem le_kernel :
    relN (setData T (base T)).Rel (0+1) ≤ (action hn ho).ker := by
  apply Subgroup.normalClosure_le_normal
  rintro _ ⟨w, ⟨j,hj,hw⟩,rfl⟩
  rcases (show j = 0 ∨ j = 0+1 by omega) with rfl | rfl
  · rw [setData_rel_of_le T (base T) le_rfl,T.ih3_zero] at hw
    obtain rfl := Set.mem_singleton_iff.mp hw
    exact one_mem _
  · rw [setData_rel_succ, show (base T).Rel = relDef T from rfl, relDef] at hw
    obtain ⟨x,rfl,_,hx⟩ := hw
    obtain ⟨c,rfl⟩ := List.length_eq_one_iff.mp hx
    rw [List.flatten_replicate_singleton]
    exact triv_rep hn ho c

end Burnside253.First
end

-- Burnside253/First/NFPow
section
-- Adapted in December 2026 from the Burnside367 rank-one construction. GPL-3.0-only.
/-
SPDX-License-Identifier: GPL-3.0-only
Derived from M. Matveeva, BurnsideOdd/LowRank.lean and LowRankB.lean,
45336ab361e6a1723b88e46ee911ce49f8bb3781. Independent of the large-n interface.
-/


namespace Burnside253.First
open BurnsideOdd BurnsideOdd.Ind BurnsideOdd.S71d
set_option linter.unusedSectionVars false
set_option linter.style.longLine false
variable {m : ℕ}
section Pow

theorem mk_pow_flatten (M : ℕ) (A : Wd m) :
    FreeGroup.mk (List.replicate M A).flatten = (FreeGroup.mk A) ^ M := by
  induction M with
  | zero => rfl
  | succ M ih => rw [flatten_rep_succ, ← FreeGroup.mul_mk, ih, pow_succ]

theorem mk_rep (k : ℕ) (p : Fin m × Bool) :
    FreeGroup.mk (List.replicate k p) = (FreeGroup.mk [p]) ^ k := by
  rw [← mk_pow_flatten, List.flatten_replicate_singleton]

theorem mk_conj (U X : Wd m) :
    FreeGroup.mk (U ++ X ++ FreeGroup.invRev U) =
      FreeGroup.mk U * FreeGroup.mk X * (FreeGroup.mk U)⁻¹ := by
  rw [FreeGroup.inv_mk, FreeGroup.mul_mk, FreeGroup.mul_mk]

theorem invRev_cons' (p : Fin m × Bool) (U : Wd m) :
    FreeGroup.invRev (p :: U) = FreeGroup.invRev U ++ [li p] := by
  simp [FreeGroup.invRev]

theorem decomp : ∀ (B : Wd m), FreeGroup.IsReduced B → B ≠ [] →
    ∃ U C, B = U ++ C ++ FreeGroup.invRev U ∧ C ≠ [] ∧ ∀ p D, C ≠ p :: (D ++ [li p]) := by
  intro B
  induction h : B.length using Nat.strong_induction_on generalizing B with
  | _ l ih =>
    intro hB hne
    by_cases hc : ∃ p D, B = p :: (D ++ [li p])
    · obtain ⟨p, D, rfl⟩ := hc
      have hD : D ≠ [] := by
        rintro rfl
        have := adj_eq (L₁ := []) (L₂ := []) hB rfl
        exact li_ne p this.symm
      have hDr : FreeGroup.IsReduced D := FreeGroup.IsReduced.infix hB
        ⟨[p], [li p], by simp⟩
      obtain ⟨U, C, eD, hC, hC'⟩ := ih D.length (by rw [← h]; simp; omega) D rfl hDr hD
      refine ⟨p :: U, C, ?_, hC, hC'⟩
      rw [invRev_cons', eD]
      simp
    · refine ⟨[], B, by simp [FreeGroup.invRev], hne, fun p D e => hc ⟨p, D, e⟩⟩

theorem run_or_break {C : Wd m} (hC : FreeGroup.IsReduced C) (hne : C ≠ []) :
    (∃ e p, C = List.replicate e p) ∨ ∃ x y, [x, y] <:+: C ∧ x.1 ≠ y.1 := by
  by_cases h : ∃ x y, [x, y] <:+: C ∧ x.1 ≠ y.1
  · exact Or.inr h
  · left
    obtain ⟨a, L, rfl⟩ : ∃ a L, C = a :: L := by
      cases C with
      | nil => exact absurd rfl hne
      | cons a L => exact ⟨a, L, rfl⟩
    have hall := all_eq_of_no_break hC (fun x y hxy => by
      by_contra h3
      exact h ⟨x, y, hxy, h3⟩)
    exact ⟨_, a, List.eq_replicate_iff.mpr ⟨rfl, hall⟩⟩

theorem conj_pow_shift {G : Type*} [Group G] (u a d b : G) (j : ℕ) :
    (u * a * d * b * u⁻¹) ^ (j + 1) = u * a * d * (b * a * d) ^ j * b * u⁻¹ := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ _ (j + 1), ih, pow_succ (b * a * d) j]
    generalize (b * a * d) ^ j = y
    group

theorem last_app {X C : Wd m} {q : Fin m × Bool} (hq : C.getLast? = some q) :
    (X ++ C).getLast? = some q := by
  rw [List.getLast?_append, hq]
  rfl

theorem gen_ne_of_adj {L₁ L₂ : Wd m} {a b : Fin m × Bool}
    (h : FreeGroup.IsReduced (L₁ ++ a :: b :: L₂)) (hne : a ≠ b) : a.1 ≠ b.1 :=
  fun e => hne (adj_eq h e)

variable {N : Subgroup (FreeGroup (Fin m))} [hNn : N.Normal]

theorem pi_one_iff {x : FreeGroup (Fin m)} : QuotientGroup.mk' N x = 1 ↔ x ∈ N := by
  rw [QuotientGroup.mk'_apply]
  exact QuotientGroup.eq_one_iff x

theorem pi_eq_iff {x y : FreeGroup (Fin m)} :
    QuotientGroup.mk' N x = QuotientGroup.mk' N y ↔ x⁻¹ * y ∈ N := by
  rw [← pi_one_iff, map_mul, map_inv, inv_mul_eq_one]

theorem run_pow_one {n : ℕ} (hN : ∀ c : Fin m × Bool, FreeGroup.mk (List.replicate n c) ∈ N)
    (U : Wd m) (e : ℕ) (p : Fin m × Bool) :
    QuotientGroup.mk' N (FreeGroup.mk (U ++ List.replicate e p ++ FreeGroup.invRev U)) ^ n = 1 := by
  rw [← map_pow, pi_one_iff, mk_conj, conj_pow, mk_rep, ← pow_mul, mul_comm e n, pow_mul,
    ← mk_rep]
  exact hNn.conj_mem _ (pow_mem (hN p) e) _

theorem ih13_core {n : ℕ} (hodd : n % 2 = 1)
    (hN : ∀ c : Fin m × Bool, FreeGroup.mk (List.replicate n c) ∈ N) {B : Wd m} (hB : NF n B)
    (hpow : QuotientGroup.mk' N (FreeGroup.mk B) ^ n ≠ 1) :
    ∃ (K M₀ : ℕ) (W Z At : Wd m), K ≤ M₀ ∧
      (∀ M, M₀ ≤ M → NF n (W ++ (List.replicate (M - K) At).flatten ++ Z) ∧
        QuotientGroup.mk' N (FreeGroup.mk (W ++ (List.replicate (M - K) At).flatten ++ Z)) =
          QuotientGroup.mk' N (FreeGroup.mk B) ^ M) ∧
      ∃ g : FreeGroup (Fin m),
        QuotientGroup.mk' N (g * FreeGroup.mk B * g⁻¹) = QuotientGroup.mk' N (FreeGroup.mk At) := by
  set π := QuotientGroup.mk' N
  have hB0 : B ≠ [] := by
    rintro rfl
    apply hpow
    show π 1 ^ n = 1
    rw [map_one, one_pow]
  obtain ⟨U, C, eB, hC0, hC'⟩ := decomp B hB.1 hB0
  have nC : NF n C := hB.infix (by rw [eB]; exact ⟨U, FreeGroup.invRev U, rfl⟩)
  have nUC : NF n (U ++ C) := hB.infix (by rw [eB]; exact List.infix_append_left)
  have nCU : NF n (C ++ FreeGroup.invRev U) :=
    hB.infix (by rw [eB, List.append_assoc]; exact List.infix_append_right)
  have hnr : ∀ e p, C ≠ List.replicate e p := by
    rintro e p rfl
    exact hpow (by rw [eB]; exact run_pow_one hN U e p)
  obtain ⟨p, hp⟩ : ∃ p, C.head? = some p := by
    cases C with
    | nil => exact absurd rfl hC0
    | cons p _ => exact ⟨p, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, C.getLast? = some q := by
    cases h : C.getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.mp h) hC0
    | some q => exact ⟨q, rfl⟩
  have hBconj : FreeGroup.mk B = FreeGroup.mk U * FreeGroup.mk C * (FreeGroup.mk U)⁻¹ := by
    rw [eB, mk_conj]
  by_cases hpq : p.1 = q.1
  ·
    have hpq' : p = q := by
      obtain ⟨C₁, rfl⟩ : ∃ C₁, C = p :: C₁ := by
        cases C with
        | nil => exact absurd rfl hC0
        | cons p' C₁ => simp at hp; exact ⟨C₁, by rw [hp]⟩
      cases C₁ with
      | nil => simp at hq; exact hq
      | cons c C₂ =>
        have e1 := (List.dropLast_append_getLast? q hq).symm
        rw [List.dropLast_cons_cons] at e1
        by_contra hne
        have hq' : q = li p := by
          obtain ⟨p1, p2⟩ := p
          obtain ⟨q1, q2⟩ := q
          simp only at hpq hne ⊢
          subst hpq
          cases p2 <;> cases q2 <;> simp_all [li]
        exact hC' p (List.dropLast (c :: C₂)) (by rw [← hq']; exact e1)
    subst hpq'
    obtain ⟨e1, C', eC, hC'p⟩ := exists_run_prefix p C
    obtain ⟨D, e2, eC', hD⟩ := exists_run_suffix p C'
    rw [eC'] at eC
    have he1 : 1 ≤ e1 := by
      by_contra h0
      obtain rfl : e1 = 0 := by omega
      rw [eC'] at hC'p
      simp only [List.replicate_zero, List.nil_append] at eC
      rw [← eC] at hC'p
      exact hC'p hp
    have hD0 : D ≠ [] := by
      rintro rfl
      exact hnr (e1 + e2) p (by rw [eC, List.replicate_add]; simp)
    have he2 : 1 ≤ e2 := by
      by_contra h0
      obtain rfl : e2 = 0 := by omega
      simp only [List.replicate_zero, List.append_nil] at eC
      have : C.getLast? = D.getLast? := by
        rw [eC, List.getLast?_append]
        cases h : D.getLast? with
        | none => exact absurd (List.getLast?_eq_none_iff.mp h) hD0
        | some z => rfl
      rw [hq] at this
      exact hD this.symm
    have hCr : FreeGroup.IsReduced C := nC.1
    obtain ⟨d0, D1, eD⟩ : ∃ d0 D1, D = d0 :: D1 := by
      cases D with
      | nil => exact absurd rfl hD0
      | cons d0 D1 => exact ⟨d0, D1, rfl⟩
    have hd0 : d0.1 ≠ p.1 := by
      have hne : p ≠ d0 := by
        intro e
        apply hC'p
        rw [eC', eD, ← e]
        rfl
      obtain ⟨e1', he1'⟩ : ∃ e1', e1 = e1' + 1 := ⟨e1 - 1, by omega⟩
      have : FreeGroup.IsReduced (List.replicate e1' p ++ p :: d0 :: (D1 ++ List.replicate e2 p)) := by
        rw [eC, eD, he1', List.replicate_succ'] at hCr
        simpa using hCr
      exact fun e => gen_ne_of_adj this hne e.symm
    obtain ⟨dl, hdl⟩ : ∃ dl, D.getLast? = some dl := by
      cases h : D.getLast? with
      | none => exact absurd (List.getLast?_eq_none_iff.mp h) hD0
      | some z => exact ⟨z, rfl⟩
    have hdl1 : dl.1 ≠ p.1 := by
      have hne : dl ≠ p := fun e => hD (by rw [hdl, e])
      obtain ⟨e2', he2'⟩ : ∃ e2', e2 = e2' + 1 := ⟨e2 - 1, by omega⟩
      have eD' := (List.dropLast_append_getLast? dl hdl).symm
      have : FreeGroup.IsReduced ((List.replicate e1 p ++ D.dropLast) ++ dl :: p ::
          List.replicate e2' p) := by
        rw [eC, he2', List.replicate_succ] at hCr
        rw [eD'] at hCr
        simpa using hCr
      exact gen_ne_of_adj this hne
    have hC2 := nC.2 p e1 (by rw [eC]; exact List.infix_append_left)
    have hC3 := nC.2 p e2 (by rw [eC, ← List.append_assoc]; exact List.infix_append_right)
    set e := e1 + e2 with he
    have hen : e < n := by omega
    have hen' : 1 ≤ e := by omega
    obtain ⟨R, nR, hR0, hRg, hRπ⟩ : ∃ R : Wd m, NF n R ∧ R ≠ [] ∧ (∀ y ∈ R, y.1 = p.1) ∧
        π (FreeGroup.mk R) = π (FreeGroup.mk (List.replicate e p)) := by
      by_cases h2e : 2 * e < n
      · exact ⟨List.replicate e p, nf_rep p h2e, by simp only [ne_eq, List.replicate_eq_nil_iff]; omega,
          fun y hy => by rw [eq_of_mem_rep hy], rfl⟩
      · refine ⟨List.replicate (n - e) (li p), nf_rep _ (by omega),
          by simp only [ne_eq, List.replicate_eq_nil_iff]; omega,
          fun y hy => by rw [eq_of_mem_rep hy], ?_⟩
        symm
        rw [pi_eq_iff]
        have := flip_mem hN [] [] p (a := e) (b := n - e) (by omega)
        simpa using this
    obtain ⟨r0, hr0⟩ : ∃ r0, R.head? = some r0 := by
      cases R with
      | nil => exact absurd rfl hR0
      | cons r0 _ => exact ⟨r0, rfl⟩
    have hr0g : r0.1 = p.1 := hRg r0 (List.mem_of_head? hr0)
    set At := R ++ D with hAt
    have hAth : At.head? = some r0 := by
      rw [hAt, List.head?_append, hr0]
      rfl
    have hAtl : At.getLast? = some dl := last_app hdl
    have nD : NF n D := nC.infix (by rw [eC]; exact ⟨List.replicate e1 p, List.replicate e2 p, by simp⟩)
    have nAt : NF n At := by
      refine NF.append nR nD ?_
      intro a ha b hb
      rw [hRg a (List.mem_of_getLast? ha)]
      rw [eD] at hb
      simp at hb
      rw [← hb]
      exact fun e' => hd0 e'.symm
    set W := U ++ List.replicate e1 p ++ D with hW
    set Z := List.replicate e2 p ++ FreeGroup.invRev U with hZ
    have eB' : B = W ++ Z := by
      rw [eB, eC, hW, hZ]
      simp
    have nW : NF n W := hB.infix (by rw [eB']; exact List.infix_append_left)
    have nZ : NF n Z := hB.infix (by rw [eB']; exact List.infix_append_right)
    have hWl : W.getLast? = some dl := last_app hdl
    have key : ∀ j, NF n (W ++ (List.replicate j At).flatten) ∧
        (W ++ (List.replicate j At).flatten).getLast? = some dl := by
      intro j
      induction j with
      | zero => simpa using ⟨nW, hWl⟩
      | succ j ih =>
        rw [flatten_rep_succ, ← List.append_assoc]
        refine ⟨NF.append ih.1 nAt ?_, last_app hAtl⟩
        intro a ha b hb
        rw [ih.2] at ha
        rw [hAth] at hb
        simp at ha hb
        rw [← ha, ← hb, hr0g]
        exact hdl1
    have eR : FreeGroup.mk B = FreeGroup.mk U * FreeGroup.mk (List.replicate e1 p) *
        FreeGroup.mk D * FreeGroup.mk (List.replicate e2 p) * (FreeGroup.mk U)⁻¹ := by
      rw [eB', hW, hZ, FreeGroup.inv_mk]
      simp only [FreeGroup.mul_mk, List.append_assoc]
    have eA : π (FreeGroup.mk At) = π (FreeGroup.mk (List.replicate e2 p)) *
        π (FreeGroup.mk (List.replicate e1 p)) * π (FreeGroup.mk D) := by
      rw [hAt, ← FreeGroup.mul_mk, map_mul, hRπ, he, Nat.add_comm e1 e2, List.replicate_add,
        ← FreeGroup.mul_mk, map_mul]
    refine ⟨1, 1, W, Z, At, le_rfl, fun M hM => ⟨?_, ?_⟩, ?_⟩
    · refine NF.append (key (M - 1)).1 nZ ?_
      intro a ha b hb
      rw [(key (M - 1)).2] at ha
      obtain ⟨e2', he2'⟩ : ∃ e2', e2 = e2' + 1 := ⟨e2 - 1, by omega⟩
      rw [hZ, he2', List.replicate_succ] at hb
      simp at ha hb
      rw [← ha, ← hb]
      exact hdl1
    · obtain ⟨j, rfl⟩ : ∃ j, M = j + 1 := ⟨M - 1, by omega⟩
      have eL : FreeGroup.mk (W ++ (List.replicate (j + 1 - 1) At).flatten ++ Z) =
          FreeGroup.mk U * FreeGroup.mk (List.replicate e1 p) * FreeGroup.mk D *
            (FreeGroup.mk At) ^ j * FreeGroup.mk (List.replicate e2 p) * (FreeGroup.mk U)⁻¹ := by
        rw [show j + 1 - 1 = j by omega, hW, hZ, FreeGroup.inv_mk, ← mk_pow_flatten]
        simp only [FreeGroup.mul_mk, List.append_assoc]
      rw [eL, eR]
      simp only [map_mul, map_pow, map_inv]
      rw [eA, conj_pow_shift]
    · refine ⟨FreeGroup.mk (List.replicate e2 p) * (FreeGroup.mk U)⁻¹, ?_⟩
      rw [eR, eA]
      simp only [map_mul, map_inv]
      group
  ·
    have hbr : ∃ x y, [x, y] <:+: C ∧ x.1 ≠ y.1 := by
      rcases run_or_break nC.1 hC0 with ⟨e, p', h⟩ | h
      · exact absurd h (hnr e p')
      · exact h
    obtain ⟨x, y, hxy, hne⟩ := hbr
    have key : ∀ j, NF n (U ++ (List.replicate (j + 1) C).flatten) := by
      intro j
      induction j with
      | zero => simpa using nUC
      | succ j ih =>
        rw [flatten_rep_succ, ← List.append_assoc]
        refine NF.append ih nC ?_
        intro a ha b hb
        rw [flatten_rep_succ, ← List.append_assoc, last_app hq] at ha
        rw [hp] at hb
        simp at ha hb
        rw [← ha, ← hb]
        exact fun e => hpq e.symm
    refine ⟨0, 1, U, FreeGroup.invRev U, C, by omega, fun M hM => ⟨?_, ?_⟩,
      (FreeGroup.mk U)⁻¹, ?_⟩
    · obtain ⟨j, rfl⟩ : ∃ j, M = j + 1 := ⟨M - 1, by omega⟩
      rw [Nat.sub_zero, flatten_rep_succ, ← List.append_assoc]
      refine NF.glue ?_ nCU hxy hne
      have := key j
      rw [flatten_rep_succ, ← List.append_assoc] at this
      exact this
    · rw [Nat.sub_zero, mk_conj, mk_pow_flatten, hBconj, ← map_pow, conj_pow]
    · rw [hBconj]
      congr 1
      group

end Pow

end Burnside253.First
end

-- Burnside253/First/One
section
-- Adapted in December 2026 from the Burnside367 rank-one construction. GPL-3.0-only.
/- SPDX-License-Identifier: GPL-3.0-only
Parts adapted from M. Matveeva's LowRank.lean and LowRankB.lean. -/


namespace Burnside253.First
open BurnsideOdd BurnsideOdd.Ind BurnsideOdd.S71d Burnside253.Stage
set_option linter.unusedSectionVars false
set_option linter.style.longLine false
variable {m n τ : ℕ} (T : TowerFull m n τ 0 ((0 : ℕ) : ℕ∞))
theorem rel1_letter (c : Fin m × Bool) : List.replicate n c ∈ relDef T := by
  unfold relDef
  refine ⟨[c], by rw [List.flatten_replicate_singleton], ?_, rfl⟩
  show FreeGroup.IsReduced (List.replicate n c ++ List.replicate n c)
  rw [← List.replicate_add]
  exact isReduced_rep _ _

theorem relN_normal (D : RankData m) : (relN (setData T D).Rel (0 + 1)).Normal := by
  unfold relN
  exact Subgroup.normalClosure_normal

theorem relN_letter (D : RankData m) (hD : D.Rel = relDef T) (c : Fin m × Bool) :
    FreeGroup.mk (List.replicate n c) ∈ relN (setData T D).Rel (0 + 1) := by
  apply Subgroup.subset_normalClosure
  refine ⟨_, ⟨0 + 1, le_rfl, ?_⟩, rfl⟩
  rw [setData_rel_succ, hD]
  exact rel1_letter T c
theorem fr_run (D : RankData m) (hD : D.Rel = relDef T) {α : ℕ} (hα : 1 ≤ α) (p : ℕ)
    (e : Fin m × Bool) : FreeMod n (setData T D).Rel α (0 + 1) (List.replicate p e) := by
  refine ⟨isReduced_rep p e, fun V hV hVr hin => ?_⟩
  have hV0 : V ≠ [] := by
    rintro rfl
    exact absurd (hV [] 0 rfl) (by omega)
  have hVe : ∀ x ∈ V, x = e := by
    intro x hx
    obtain ⟨j, rfl⟩ : ∃ j, α = j + 1 := ⟨α - 1, by omega⟩
    have : x ∈ (List.replicate (j + 1) V).flatten := by
      rw [List.replicate_succ, List.flatten_cons]
      exact List.mem_append_left _ hx
    exact eq_of_mem_rep (hin.subset this)
  have hVr' : V = (List.replicate V.length [e]).flatten := by
    rw [List.flatten_replicate_singleton]
    exact List.eq_replicate_iff.mpr ⟨rfl, hVe⟩
  have h1 : V.length = 1 := hV _ _ hVr'
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp h1
  have hxe : x = e := hVe x (by simp)
  apply hVr 1 le_rfl le_rfl
  rw [show (1 : ℕ) = 0 + 1 from rfl, setData_rel_succ, hD, List.flatten_replicate_singleton, hxe]
  exact rel1_letter T e


theorem NF.reverse {X : Wd m} (h : NF n X) : NF n (FreeGroup.invRev X) := by
  refine ⟨BurnsideOdd.isReduced_invRev h.1, fun c k hk => ?_⟩
  have h' := BurnsideOdd.infix_invRev hk
  rw [invRev_rep] at h'
  exact h.2 _ _ h'

variable (hτ : 5 ≤ τ) (hn : 3 ≤ n) (hodd : n % 2 = 1) (hT : T.toTower.RelSpecUpTo 0)
include hτ hn hodd hT

theorem mem_can1_iff {A : Wd m} : A ∈ (base T).Can ↔ NF n A := Iff.rfl
theorem can_self_of_nf {A : Wd m} (h : NF n A) : (base T).can A = A := can1_fix h

theorem comp_ih8 (A B : Wd m) :
    (FreeGroup.mk A)⁻¹ * FreeGroup.mk B ∈ relN (setData T (base T)).Rel (0 + 1) ↔
       (base T).can A = (base T).can B := by
  have hNn := relN_normal T (base T)
  have hN := relN_letter T (base T) rfl
  change _ ↔ can1 n A = can1 n B
  constructor
  · intro h
    have hh := MonoidHom.mem_ker.mp (le_kernel hn hodd T h)
    rw [map_mul,map_inv,inv_mul_eq_one] at hh
    rw [← eval_nil hn hodd A, ← eval_nil hn hodd B, hh]
  · intro h
    have ha := pi_eq_iff.mpr (can1_mem hodd hN A)
    have hb := pi_eq_iff.mpr (can1_mem hodd hN B)
    rw [h] at ha
    exact pi_eq_iff.mp (ha.trans hb.symm)

theorem canon : Canonical T (base T) := by
  have h8 := comp_ih8 T hτ hn hodd hT
  have sub : (base T).Can ⊆ T.Can 0 :=
    fun _ h => T.toTower.mem_can_zero_of_isReduced ((mem_can1_iff T hτ hn hodd hT).mp h).1
  refine ⟨relSpec_of T _ rfl, ?_, ?_, sub, ?_, fun _ h => can1_fix h, ?_, h8, ?_⟩
  · intro A
    apply (h8 A _).mp
    rw [T.can_zero, FreeGroup.reduce.self, inv_mul_cancel]
    exact one_mem _
  · ext A
    exact ⟨fun h => ⟨A, sub h, can1_fix h⟩, by
      rintro ⟨B,_,rfl⟩
      exact nf_can1 hn hodd B⟩
  · intro A hA hb
    refine ⟨T.toTower.mem_can_isReduced le_rfl hA, fun c j hj => ?_⟩
    have hr : (List.replicate n [c]).flatten ∈ (base T).Rel := by
      rw [List.flatten_replicate_singleton]
      exact rel1_letter T c
    have he := hb [c] (List.replicate j c) hr
      ⟨j, by rw [List.flatten_replicate_singleton]⟩ hj
    simp only [List.length_replicate,List.length_singleton,mul_one] at he
    omega
  · intro A
    have hnrm := relN_normal T (base T)
    have hx := pi_eq_iff.mpr (can1_mem hodd (relN_letter T (base T) rfl) A)
    have hy : (base T).can (FreeGroup.invRev (can1 n A)) = FreeGroup.invRev (can1 n A) :=
      can1_fix (nf_can1 hn hodd A).reverse
    refine Eq.trans ((h8 _ _).mp ?_) hy
    rw [← pi_eq_iff, ← FreeGroup.inv_mk, ← FreeGroup.inv_mk, map_inv, map_inv,hx]
  · intro A u hA hu hne hmem
    have h := (h8 [] u).mp (by
      rw [show FreeGroup.mk ([] : Wd m) = 1 from rfl, inv_one,one_mul]
      exact hmem)
    change [] = can1 n u at h
    exact hne ((can1_fix ((show NF n A from hA).infix hu)).symm.trans h.symm)
theorem tailFree_rank1 : Ind12.TailFree T (base T) := by
  intro A A₁ hA hpre
  rw [mem_can1_iff T hτ hn hodd hT] at hA
  refine ⟨A₁, [], List.prefix_refl _, ?_, S71d.freeMod_nil' _ (by omega)⟩
  rw [List.append_nil]
  exact can_self_of_nf T hτ hn hodd hT (hA.infix hpre.isInfix)

theorem prop719Nil_rank1 :
    S71d.Prop719Nil T (base T) (S71d.Fr1 T (base T)) := by
  intro A B A'' B'' hA hB hA'' hB'' hW
  rw [mem_can1_iff T hτ hn hodd hT] at hA hB
  have nA := hA.infix hA''.isInfix
  have nB := hB.infix hB''.isInfix
  have hWr : FreeGroup.IsReduced (A'' ++ B'') := T.toTower.mem_can_isReduced le_rfl hW
  have hτ1 : 1 ≤ τ - 1 := by omega
  by_cases hnf : NF n (A'' ++ B'')
  · refine ⟨A'', [], B'', List.prefix_refl _, List.suffix_refl _, ?_,
      S71d.freeMod_nil' _ hτ1, fun _ _ => can_self_of_nf T hτ hn hodd hT hnf⟩
    rw [List.append_nil]
    exact can_self_of_nf T hτ hn hodd hT hnf
  · have : ∃ c k, List.replicate k c <:+: A'' ++ B'' ∧ n ≤ 2 * k := by
      by_contra hno
      apply hnf
      refine ⟨hWr, fun c k hk => ?_⟩
      by_contra h2
      exact hno ⟨c, k, hk, by omega⟩
    obtain ⟨c, k, hk, hkn⟩ := this
    obtain ⟨A₀, a, eA, hA₀⟩ := exists_run_suffix c A''
    obtain ⟨b, B₀, eB, hB₀⟩ := exists_run_prefix c B''
    have eW : A'' ++ B'' = A₀ ++ List.replicate (a + b) c ++ B₀ := by
      rw [eA, eB, List.replicate_add]
      simp only [List.append_assoc]
    have ha : 2 * a < n := nA.2 c a (by rw [eA]; exact List.infix_append_right)
    have hb : 2 * b < n := nB.2 c b (by rw [eB]; exact List.infix_append_left)
    have hk1 : 1 ≤ k := by omega
    rw [eW] at hk
    have hab : k ≤ a + b := by
      rcases run_split hA₀ hB₀ hk with h | h | h
      · have := nA.2 c k (by rw [eA]; exact h.trans List.infix_append_left); omega
      · have := nB.2 c k (by rw [eB]; exact h.trans List.infix_append_right); omega
      · exact h
    have ha1 : 1 ≤ a := by omega
    have hb1 : 1 ≤ b := by omega
    set p := n - (a + b) with hp
    have hp1 : 1 ≤ p := by omega
    have hp2 : 2 * p < n := by omega
    have jA : ∀ x ∈ A₀.getLast?, ∀ y ∈ (List.replicate p (li c)).head?, x.1 ≠ y.1 := by
      intro x hx y hy exy
      have hy' : y = li c := eq_of_mem_rep (List.mem_of_head? hy)
      rw [hy'] at exy
      obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      have hred : FreeGroup.IsReduced (A₀.dropLast ++ x :: c :: List.replicate a' c) := by
        have e1 : A₀ = A₀.dropLast ++ [x] :=
          (List.dropLast_append_getLast? x hx).symm
        have := hA''.isInfix
        have h2 := FreeGroup.IsReduced.infix hA.1 hA''.isInfix
        rw [eA, e1] at h2
        simpa [List.replicate_succ] using h2
      have := adj_eq hred exy
      rw [this] at hx
      exact hA₀ hx
    have jB : ∀ x ∈ (A₀ ++ List.replicate p (li c)).getLast?, ∀ y ∈ B₀.head?, x.1 ≠ y.1 := by
      intro x hx y hy exy
      have hx' : x = li c := by
        rw [List.getLast?_append, List.getLast?_replicate, ite_eq_right_iff.mpr (fun h => absurd h (by omega))] at hx
        simp at hx
        exact hx.symm
      rw [hx'] at exy
      obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      obtain ⟨B₁, rfl⟩ : ∃ B₁, B₀ = y :: B₁ := by
        cases B₀ with
        | nil => simp at hy
        | cons y' B₁ => simp at hy; exact ⟨B₁, by rw [hy]⟩
      have hred : FreeGroup.IsReduced (List.replicate b' c ++ c :: y :: B₁) := by
        have h2 := FreeGroup.IsReduced.infix hB.1 hB''.isInfix
        rw [eB] at h2
        simpa [List.replicate_succ'] using h2
      have := adj_eq hred exy
      rw [← this] at hB₀
      exact hB₀ rfl
    have nW' : NF n (A₀ ++ List.replicate p (li c) ++ B₀) :=
      NF.append (NF.append (nA.infix (by rw [eA]; exact List.infix_append_left))
        (nf_rep _ hp2) jA) (nB.infix (by rw [eB]; exact List.infix_append_right)) jB
    have hcan : (base T).can (A'' ++ B'') =
        A₀ ++ List.replicate p (li c) ++ B₀ := by
      rw [← can_self_of_nf T hτ hn hodd hT nW']
      have h8 := comp_ih8 T hτ hn hodd hT (A'' ++ B'')
        (A₀ ++ List.replicate p (li c) ++ B₀)
      have := relN_normal T (base T)
      refine h8.mp ?_
      rw [eW]
      exact flip_mem (relN_letter T _ rfl) A₀ B₀ c (by omega)
    refine ⟨A₀, List.replicate p (li c), B₀, ⟨_, eA.symm⟩, ⟨_, eB.symm⟩, hcan,
      fr_run T _ rfl hτ1 p (li c), fun h1 _ => ?_⟩
    exfalso
    have := congrArg List.length eA
    rw [h1, List.length_append, List.length_replicate] at this
    omega

theorem ih11_rank1 : ∀ (A L₁ R₁ L₂ R₂ : Wd m), Primitive A → CycRed A →
    (∀ j, j ≤ 0 + 1 → (List.replicate n A).flatten ∉
      (setData T (base T)).Rel j) →
    L₁ ++ (List.replicate τ A).flatten ++ R₁ ∈ (base T).Can →
    L₂ ++ (List.replicate τ A).flatten ++ R₂ ∈ (base T).Can →
    ∀ N, τ ≤ N → L₁ ++ (List.replicate N A).flatten ++ R₂ ∈ (base T).Can := by
  intro A L₁ R₁ L₂ R₂ hp hc hrel h1 h2 N hN
  rw [mem_can1_iff T hτ hn hodd hT] at h1 h2 ⊢
  have hAr : FreeGroup.IsReduced A := FreeGroup.IsReduced.infix hc List.infix_append_left
  obtain ⟨a₀, A', rfl⟩ : ∃ a₀ A', A = a₀ :: A' := by
    cases A with
    | nil => exact absurd (hp [] 0 rfl) (by omega)
    | cons a₀ A' => exact ⟨a₀, A', rfl⟩
  have hbr : ∃ x y, [x, y] <:+: a₀ :: A' ∧ x.1 ≠ y.1 := by
    by_contra hno
    have hno' : ∀ x y, [x, y] <:+: a₀ :: A' → x.1 = y.1 := by
      intro x y hxy
      by_contra h3
      exact hno ⟨x, y, hxy, h3⟩
    have hall := all_eq_of_no_break hAr hno'
    have e : a₀ :: A' = (List.replicate (a₀ :: A').length [a₀]).flatten := by
      rw [List.flatten_replicate_singleton]
      exact List.eq_replicate_iff.mpr ⟨rfl, hall⟩
    have hl := hp _ _ e
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hl
    apply hrel 1 le_rfl
    rw [show (1 : ℕ) = 0 + 1 from rfl, setData_rel_succ, hx]
    show List.flatten (List.replicate n [x]) ∈ relDef T
    rw [List.flatten_replicate_singleton]
    exact rel1_letter T x
  obtain ⟨x, y, hxy, hne⟩ := hbr
  set A := a₀ :: A'
  have hτ2 : 2 ≤ τ := by omega
  have hAA : NF n (A ++ A) := by
    refine h1.infix ?_
    have := pow_prefix L₁ R₁ A (j := 2) (t := τ) (by omega)
    rw [flatten_rep_two] at this
    exact List.infix_append_right.trans this
  have hL : ∀ j, NF n (L₁ ++ (List.replicate (j + 1) A).flatten) := by
    intro j
    induction j with
    | zero => exact h1.infix (pow_prefix L₁ R₁ A (by omega))
    | succ i ih =>
      have e : L₁ ++ (List.replicate (i + 1 + 1) A).flatten =
          (L₁ ++ (List.replicate i A).flatten) ++ A ++ A := by
        rw [flatten_rep_succ, flatten_rep_succ]
        simp only [List.append_assoc]
      rw [e]
      refine NF.glue ?_ hAA hxy hne
      rw [flatten_rep_succ] at ih
      simpa only [List.append_assoc] using ih
  obtain ⟨i, rfl⟩ : ∃ i, N = i + 1 := ⟨N - 1, by omega⟩
  have e : L₁ ++ (List.replicate (i + 1) A).flatten ++ R₂ =
      (L₁ ++ (List.replicate i A).flatten) ++ A ++ R₂ := by
    rw [flatten_rep_succ]
    simp only [List.append_assoc]
  rw [e]
  refine NF.glue ?_ ?_ hxy hne
  · have := hL i
    rw [flatten_rep_succ] at this
    simpa only [List.append_assoc] using this
  · refine h2.infix ?_
    have := pow_suffix L₂ R₂ A (j := 1) (t := τ) (by omega)
    rwa [flatten_rep_one] at this

theorem ih13_rank1 : ∀ (A : Wd m),
    FreeGroup.mk A ^ n ∉ relN (setData T (base T)).Rel (0 + 1) →
    ∃ (K M₀ : ℕ) (W Z At : Wd m), K ≤ M₀ ∧
      (∀ M, M₀ ≤ M → (base T).can (List.replicate M A).flatten =
        W ++ (List.replicate (M - K) At).flatten ++ Z) ∧
      ∃ g : FreeGroup (Fin m), g * FreeGroup.mk A * g⁻¹ * (FreeGroup.mk At)⁻¹ ∈
        relN (setData T (base T)).Rel (0 + 1) := by
  intro A hA
  have hNn := relN_normal T (base T)
  have hN := relN_letter T (base T) rfl
  have hAB : QuotientGroup.mk' (relN (setData T (base T)).Rel (0 + 1))
      (FreeGroup.mk A) = QuotientGroup.mk' _ (FreeGroup.mk (can1 n A)) :=
    pi_eq_iff.mpr (can1_mem hodd hN A)
  have hpow : QuotientGroup.mk' (relN (setData T (base T)).Rel (0 + 1))
      (FreeGroup.mk (can1 n A)) ^ n ≠ 1 := by
    rw [← hAB, ← map_pow]
    intro h
    exact hA (pi_one_iff.mp h)
  obtain ⟨K, M₀, W, Z, At, hK, hM, g, hg⟩ := ih13_core hodd hN (nf_can1 (by omega) hodd A) hpow
  refine ⟨K, M₀, W, Z, At, hK, fun M hM' => ?_, g, ?_⟩
  · obtain ⟨hnf, heq⟩ := hM M hM'
    rw [← can_self_of_nf T hτ hn hodd hT hnf]
    refine (comp_ih8 T hτ hn hodd hT _ _).mp ?_
    rw [← pi_eq_iff, heq, mk_pow_flatten, map_pow, hAB]
  · rw [← pi_one_iff]
    simp only [map_mul, map_inv]
    rw [hAB, mul_inv_eq_one, ← hg]
    simp only [map_mul, map_inv]

end Burnside253.First
end

-- Burnside253/Seed
section
-- Adapted in December 2026 from the Burnside367 rank-one construction. GPL-3.0-only.
/- SPDX-License-Identifier: GPL-3.0-only -/


namespace Burnside253.First
open BurnsideOdd BurnsideOdd.Ind BurnsideOdd.S71d Burnside253.Stage
variable {m n τ : ℕ}

/-- No assumption on the later ranks or the canonical algorithm at those ranks. -/
theorem initial (hn : 3 ≤ n) (ho : n % 2 = 1) (hτ : 5 ≤ τ)
    (T : TowerFull m n τ 0 ((0 : ℕ) : ℕ∞)) (ht : DecTriv T) :
    ∃ U : TowerFull m n τ 0 ((1 : ℕ) : ℕ∞), U.toTower.RelSpecUpTo 1 ∧ SidesFree U ∧
      U.ExtendsBelow T 1 ∧ (∀ W, U.can 1 W = can1 n W) ∧ (∀ W, W ∈ U.Can 1 ↔ NF n W) := by
  have hT : T.toTower.RelSpecUpTo 0 := relSpecUpTo_zero _
  let D := base T
  have c := canon T hτ hn ho hT
  have sub : ∀ u v, Fr1 T D u → v <:+: u → Fr1 T D v :=
    fun _ _ hu h => ⟨FreeGroup.IsReduced.infix hu.1 h,
      fun a ha ha' hs => hu.2 a ha ha' (hs.trans h)⟩
  have inc : ∀ u, Fr1 T D u → Fr T D u :=
    fun _ hu => ⟨hu.1, fun a ha ha' hs =>
      hu.2 a ha ha' ((TowerFull.pow_prefix_le (show τ - 1 ≤ τ by omega)).isInfix.trans hs)⟩
  have sides : SidesQ T D (Fr1 T D) := by
    intro A B _ _
    rw [(ht A B).1, (ht A B).2.1]
    exact ⟨freeMod_nil' _ (by omega), freeMod_nil' _ (by omega)⟩
  have letters : ExtraLetterWith T D (Fr1 T D) := by
    intro A B _ _
    rw [(ht A B).1, (ht A B).2.1]
    exact ⟨fun _ x _ => fr_run T D rfl (show 1 ≤ τ - 1 by omega) 1 x,
      fun x _ _ => fr_run T D rfl (show 1 ≤ τ - 1 by omega) 1 x⟩
  have mid := dec719_of_nil T D ht c.can_ext c.ih2 (prop719Nil_rank1 T hτ hn ho hT)
  obtain ⟨j, side⟩ := throughQ T D (Fr1 T D) sub inc hT c.relSpec c.can_ext c.ih1 c.ih2
    c.ih4 c.ih6 c.ih7 c.ih8 c.ih9 (ih11_rank1 T hτ hn ho hT)
    (tailFree_rank1 T hτ hn ho hT) mid sides letters
  have st : RankStep T (withDecQ T D (Fr1 T D)) :=
    ⟨j.relSpec, j.can_ext, j.ih1, j.ih2, j.ih4, j.ih6, j.ih7, j.ih8, j.ih9,
      j.ih10, j.ih10_succ, j.ih11, j.ih12, ih13_rank1 T hτ hn ho hT⟩
  have hn1 : 1 ≤ n := by omega
  have h2 : 2 ≤ τ := by omega
  refine ⟨assemble hn1 h2 T hT _ st, assemble_relSpecUpTo hn1 h2 T hT _ st,
    sidesFree_assemble hn1 h2 T hT _ st side, assemble_extends hn1 h2 T hT _ st, ?_, ?_⟩
  · intro W
    change (setData T (withDecQ T D (Fr1 T D))).can (0+1) W = _
    rw [setData_can_succ]
    rfl
  · intro W
    change W ∈ (setData T (withDecQ T D (Fr1 T D))).Can (0+1) ↔ _
    rw [setData_Can_succ]
    exact Iff.rfl

/-- The rank-one seed works for every odd exponent at least three, including
251 and 253. No rank-two construction is assumed here. -/
theorem exists_one (n : ℕ) (hn : 3 ≤ n) (ho : n % 2 = 1) :
    ∃ U : TowerFull 2 n 10 0 ((1 : ℕ) : ℕ∞), U.toTower.RelSpecUpTo 1 := by
  obtain ⟨U,hs,_⟩ := initial (m := 2) hn ho (by decide : 5 ≤ 10) _
    (towerZeroTriv_decTriv n 10 (by decide))
  exact ⟨U,hs⟩

end Burnside253.First
end

-- Burnside253/Global
section
-- Adapted from Burnside367.Global and M. Matveeva's Final5, Dec 2026.
-- GPL-3.0-only. The invariant need hold only on the chosen sequence.



namespace Burnside253
open BurnsideOdd BurnsideOdd.Ind Step

abbrev Invariant (n : ℕ) := ∀ j : ℕ, TowerFull 2 n 10 0 (j : ℕ∞) → Prop
variable {n w d : ℕ} (p : Parameters n w d) (I : Invariant n)

abbrev Good (k : ℕ) :=
  {T : TowerFull 2 n 10 0 ((k+1 : ℕ) : ℕ∞) // Selection.UpTo T (k+1) ∧ I (k+1) T}

/-- The open existence problem at a finite stage. -/
def Next (p : Parameters n w d) (I : Invariant n) : Prop :=
  ∀ k (s : Good I k), ∃ (D : RankData 2) (H : Input s.1 D w),
    I (k+1+1) (finish p s.1 s.2.1 D H)

theorem extend_stage (k : ℕ) (s : Good I k) (h : Next p I) :
    ∃ u : Good I (k+1), u.1.ExtendsBelow s.1 (k+1+1) := by
  obtain ⟨D,H,h'⟩ := h k s
  exact ⟨⟨_,finish_spec p s.1 s.2.1 D H (by omega),h'⟩,finish_extends p s.1 s.2.1 D H⟩

variable (first : Good I 0) (H : Next p I)

noncomputable def stages : (k : ℕ) → Good I k
  | 0 => first
  | k+1 => (extend_stage p I k (stages k) H).choose


theorem coherent : ∀ k j, j ≤ k →
    (stages p I first H k).1.ExtendsBelow (stages p I first H j).1 (j+1+1) := by
  intro k
  induction k with
  | zero =>
    intro j hj
    obtain rfl : j = 0 := by omega
    exact TowerFull.ExtendsBelow.refl _ _
  | succ k ih =>
    intro j hj
    rcases Nat.lt_or_ge j (k + 1) with h | h
    · have h1 := TowerFull.ExtendsBelow.trans
        (extend_stage p I k (stages p I first H k) H).choose_spec (ih j (by omega))
      rw [show min (k+1+1) (j+1+1) = j+1+1 by omega] at h1
      exact h1
    · obtain rfl : j = k + 1 := by omega
      exact TowerFull.ExtendsBelow.refl _ _

noncomputable def limitTower : TowerFull 2 n 10 0 ⊤ :=
  build ⊤ (fun i => (stages p I first H i).1.Rel i) (fun i => (stages p I first H i).1.Can i)
    (fun i => (stages p I first H i).1.can i) (fun i => (stages p I first H i).1.dec i)
    (fun k _ => (stages p I first H k).1.restrict (rk_pred le_rfl))
    (fun k _ j hj => (coherent p I first H k j hj).rel_eq (by omega))
    (fun k _ j hj => (coherent p I first H k j hj).can_set_eq (by omega))
    (fun k _ j hj => (coherent p I first H k j hj).can_eq (by omega))
    (fun k _ j hj => (coherent p I first H k j hj).dec_eq (by omega))

theorem limit_extends (k : ℕ) :
    (limitTower p I first H).ExtendsBelow (stages p I first H k).1 (k+1) := by
  intro j hj
  have h := coherent p I first H k j (by omega) j (by omega)
  exact ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.symm⟩

theorem limit_spec (r : ℕ) (hne : r ≠ 2) :
    (limitTower p I first H).toTower.RelSpecAt r :=
  ((limit_extends p I first H r).relSpecAt_iff (Nat.lt_succ_self r)).mpr
    (Selection.UpTo.compatible (le_trans (by decide) p.lower) le_rfl
      (stages p I first H r).2.1 (Nat.le_succ _) hne)

theorem infinite_of_next (seed : Good I 0) (step : Next p I) : Infinite (Burnside 2 n) :=
  infinite_of_tower (limitTower p I seed step) (le_trans (by decide) p.lower) (by decide) (limit_spec p I seed step)

/-- A simpler sufficient condition, without extra invariants. -/
def Local (n w : ℕ) : Prop :=
  ∀ (k : ℕ) (T : TowerFull 2 n 10 0 ((k+1 : ℕ) : ℕ∞)),
    Selection.UpTo T (k+1) → ∃ D, Input T D w

include p in
theorem infinite_of_local (ho : n % 2 = 1) (h : Local n w) : Infinite (Burnside 2 n) := by
  obtain ⟨T,ht⟩ := First.exists_one n (le_trans (by decide) p.lower) ho
  have hst : Selection.UpTo T 1 :=
    ⟨fun _ => ht 1 le_rfl, fun j hj h => False.elim (by omega)⟩
  apply infinite_of_next p (fun _ _ => True) ⟨T,hst,trivial⟩
  intro k s
  obtain ⟨D,hD⟩ := h k s.1 s.2.1
  exact ⟨D,hD,trivial⟩

theorem at253 (h : Local 253 168) :
    Infinite (FreeGroup (Fin 2) ⧸ Subgroup.normalClosure
      {g : FreeGroup (Fin 2) | ∃ x, g = x ^ 253}) :=
  infinite_of_local (d := 85) (by constructor <;> decide) (by decide) h

theorem at251 (h : Local 251 167) : Infinite (Burnside 2 251) :=
  infinite_of_local (d := 84) (by constructor <;> decide) (by decide) h

theorem at249 (h : Local 249 166) : Infinite (Burnside 2 249) :=
  infinite_of_local (d := 83) (by constructor <;> decide) (by decide) h

theorem odd_family (hn : 208 ≤ n) (ho : n % 2 = 1)
    (h : Local n ((n+83)/2)) : Infinite (Burnside 2 n) :=
  infinite_of_local (d := (n-83)/2) (by constructor <;> omega) ho h

end Burnside253
end

-- Burnside253/Assembly
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! A second route to the theorem. The local hypothesis no longer asks for
the kernel criterion, IH9, or the relator tests, and checks IH11 only at
10 and 11. This is an interface, not a construction of its input. -/

namespace Burnside253
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Action
variable {m n k w : ℕ} (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m)

structure Route (C : Chart m D.Can) (cap : ℕ := 62) : Prop where
  selected : D.Rel = Selection.nextRel T k
  definition_eq : ∀ W, D.can W = (C.eval W).val
  ok : ∀ Z, Core T D (T.can k Z) → C.ok Z
  old : ∀ Z, C.F Z = C.F (T.can k Z)
  turn : Anchored T D C
  sound : C.Sound (setData T D).toTower Subtype.val (k+1)
  reflect : C.Reflects Subtype.val
  output : ∀ q : D.Can, q.val ∈ T.Can k ∧ Fits (roots D n) (n+cap) q.val
  small : ∀ A ∈ T.Can k, Fits (roots D n) (n-104) A → (C.F A).val = A
  nonempty : ∀ A ∈ T.Can k, Fits (roots D n) (n+cap+40) A →
    (∃ X ∈ D.Can, ∃ U, U <:+: X ∧ A = T.can k U) → A ≠ [] →
    ∃ B, Readable C.ok B ∧ (setData T D).toTower.cls (k+1) A =
      (setData T D).toTower.cls (k+1) B ∧ (C.F B).val ≠ []

structure Patch (C : Chart m D.Can) (w : ℕ) : Prop extends Route T D C where
  product : ∀ A B, A ∈ D.Can → B ∈ D.Can →
    (D.dec A B).Holds n 10 0 (setData T D).Rel D.can (k+1) A B
  splice : ∀ a : Wd m, Primitive a → CycRed a →
    (∀ j, j ≤ k+1 → (List.replicate n a).flatten ∉ (setData T D).Rel j) →
    (∀ L₁ R₁ L₂ R₂ : Wd m,
      L₁ ++ (List.replicate 10 a).flatten ++ R₁ ∈ D.Can →
      L₂ ++ (List.replicate 10 a).flatten ++ R₂ ∈ D.Can →
      L₁ ++ (List.replicate 10 a).flatten ++ R₂ ∈ D.Can) ∧
    (∀ L R : Wd m, L ++ (List.replicate 10 a).flatten ++ R ∈ D.Can →
      L ++ (List.replicate 11 a).flatten ++ R ∈ D.Can)
  pre : ∀ A A₁ : Wd m, A ∈ D.Can → A₁ <+: A →
    ∃ A₁' D₁ D₃ : Wd m, CanTriAt n 10 (setData T D).Rel (k+1) (k+1) D₁ [] D₃ ∧
      A₁ = A₁' ++ D₁ ∧ D.can A₁ = A₁' ++ D₃
  rows : TwoRows (setData T D).toTower k (w+10)

variable {T D} {C : Chart m D.Can}

theorem Route.certify {cap : ℕ} (h : Route T D C cap) (hn : 208 ≤ n) (hs : Selection.UpTo T k) :
    Certificate T D C cap := by
  refine ⟨h.selected,h.definition_eq,all_checks T (by omega) D h.selected hs h.ok h.old h.turn,
    h.sound,h.reflect,h.output,?_,h.nonempty⟩
  intro A ha f
  refine ⟨?_,h.small A ha f⟩
  intro V hv
  have fit := subword_selected (q := n-104) T D (by omega) h.selected ha hv.isInfix (by omega) (f.infix hv.isInfix)
  exact h.ok V ⟨T.toTower.can_mem k le_rfl _,fit.mono (by omega)⟩

theorem Patch.input (h : Patch T D C w) (hn : 208 ≤ n) (hs : Selection.UpTo T k) :
    Step.Input T D w := by
  refine ⟨⟨(h.toRoute.certify hn hs).canonical (by omega),h.product,?_,h.pre⟩,h.rows⟩
  intro a _ _ _ _ ha hc fresh u v
  obtain ⟨cross,extend⟩ := h.splice a ha hc fresh
  exact splice10 D.Can a cross extend u v

def Patches (n w : ℕ) : Prop :=
  ∀ (k : ℕ) (T : TowerFull 2 n 10 0 ((k+1 : ℕ) : ℕ∞)),
    Selection.UpTo T (k+1) → ∃ (D : RankData 2) (C : Chart 2 D.Can), Patch T D C w

theorem Patches.local_step (h : Patches n w) (hn : 208 ≤ n) : Local n w := by
  intro i U hs
  obtain ⟨D,C,p⟩ := h i U hs
  exact ⟨D,p.input hn hs⟩

theorem via_patches (hn : 208 ≤ n) (odd : n % 2 = 1) (h : Patches n ((n+83)/2)) :
    Infinite (Burnside 2 n) := odd_family (by omega) odd (h.local_step hn)

theorem via253 (h : Patches 253 168) : Infinite (Burnside 2 253) :=
  via_patches (by decide) (by decide) h

theorem via251 (h : Patches 251 167) : Infinite (Burnside 2 251) :=
  via_patches (by decide) (by decide) h

theorem via249 (h : Patches 249 166) : Infinite (Burnside 2 249) :=
  via_patches (by decide) (by decide) h

end Burnside253
end

-- Burnside253/InsideEnds
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! A cut inside a 42-period block controls both edges of a normalized word.
All words are literal lists. The proof uses only IH 9 and IH 12 at the old
rank, and the selected roots at the new rank. -/

namespace Burnside253.Inside
open BurnsideOdd BurnsideOdd.S72 BurnsideOdd.S72c Descent

variable {α : Type} {S : Lines α} {D A L X Y W V P M : List α} {p d k : ℕ}

/-- Reversing the readings does not require any algebra on the alphabet. -/
def mirror (S : Lines α) : Lines α where
  read j U := S.read j U.reverse
  pos := fun h => S.pos h
  sub := fun h e => S.sub h e.reverse
  per := fun h => by simpa using (S.per h).reverse
  overlap := fun a b h => S.overlap a b (by simpa using h)

theorem mirror_thin (h : Thin S k X) : Thin (mirror S) k X.reverse := by
  intro j U r e
  have ex : U.reverse <:+: X := by simpa using e.reverse
  simpa using h (U := U.reverse) r ex

/-- A period and a shared block of p letters determine both extensions. -/
private theorem extend {P A B : List α} (hp : 0 < p) (hv : p ≤ P.length)
    (a : Descent.Periodic p (P++A)) (b : Descent.Periodic p (P++B))
    (l : A.length ≤ B.length) : A <+: B := by
  have eq : ∀ j, j < (P++A).length → (P++A)[j]? = (P++B)[j]? := by
    intro j
    induction j using Nat.strongRecOn with
    | ind j ih =>
      intro hj
      by_cases e : j < P.length
      · rw [List.getElem?_append_left e, List.getElem?_append_left e]
      have hj' : j < (P++B).length := by simp only [List.length_append] at *; omega
      have ha := a (j-p) (by omega)
      have hb := b (j-p) (by omega)
      rw [Nat.sub_add_cancel (by omega : p ≤ j)] at ha hb
      exact ha.symm.trans ((ih (j-p) (by omega) (by omega)).trans hb)
  rw [List.prefix_iff_eq_take]
  apply List.ext_getElem (by simp [l])
  intro j hj ht
  have e := eq (P.length+j) (by rw [List.length_append]; omega)
  rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
      Nat.add_sub_cancel_left, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem (by omega)] at e
  rw [List.getElem_take]
  exact Option.some.inj e

private theorem before {P A B : List α} (hp : 0 < p) (hv : p ≤ P.length)
    (a : S.read p (A++P)) (b : S.read p (B++P))
    (l : A.length ≤ B.length) : A <:+ B := by
  have u := (S.per a).reverse
  have v := (S.per b).reverse
  rw [List.reverse_append] at u v
  exact List.reverse_prefix.mp
    (extend hp (by simpa using hv) u v (by simpa using l))

private theorem cross (hp : 0 < p)
    (hl : 11*p ≤ M.length) (hm : S.read p (A++M)) (hv : M <+: V)
    {R : List α} (hr : R <+: V) (hR : 11*d ≤ R.length) (hx : S.read d (L++R))
    (hL : L <:+ D) (limit : A <:+ D → D.length ≤ A.length) : L <:+ A := by
  let U := V.take (min M.length R.length)
  have u : U <+: M :=
    List.prefix_of_prefix_length_le (List.take_prefix _ _) hv
      (by unfold U;rw [List.length_take];omega)
  have v : U <+: R :=
    List.prefix_of_prefix_length_le (List.take_prefix _ _) hr
      (by unfold U;rw [List.length_take];omega)
  have hv' := hv.length_le
  have hlen : 11 * min p d ≤ U.length := by unfold U; rw [List.length_take]; omega
  have ua : A++U <+: A++M := by
    obtain ⟨T,e⟩ := u
    exact ⟨T, by rw [List.append_assoc,e]⟩
  have ub : L++U <+: L++R := by
    obtain ⟨T,e⟩ := v
    exact ⟨T, by rw [List.append_assoc,e]⟩
  have a := S.sub hm ua.isInfix
  have b := S.sub hx ub.isInfix
  have he := S.overlap (S.sub a List.infix_append_right)
    (S.sub b List.infix_append_right) hlen
  subst d
  apply before hp (by omega) b a
  by_contra! e
  have := limit ((before hp (by omega) a b e.le).trans hL)
  have := hL.length_le
  omega


/-- If a long reading crosses the repaired edge, it already occurred on
the old word. No estimate for the untouched end is needed. -/
theorem left (hk : 21 ≤ k) (ra : Thin S 10 A) (rd : Thin S 10 D)
    (limit : A <:+ D → D.length ≤ A.length) (guard : P <+: A++V)
    (rp : S.read p P) (size : 21*p ≤ P.length)
    (orig : Thin S k (A++V)) : Thin S k (D++V) := by
  have hp := S.pos rp
  have seg : ∃ M, P=A++M ∧ M <+: V := by
    obtain ⟨Q,h⟩ := guard
    rcases List.append_eq_append_iff.mp h with ⟨M,e,_⟩|⟨M,e,f⟩
    · have := ra rp (show P <:+: A from ⟨[],M,e.symm⟩)
      omega
    · exact ⟨M,e,Q,f.symm⟩
  obtain ⟨M,rfl,v⟩ := seg
  have := ra (S.sub rp List.infix_append_left) List.infix_rfl
  rw [List.length_append] at size
  intro d U r e
  have big := Nat.mul_le_mul_right d hk
  rcases List.infix_append_iff.mp e with h|h|⟨L,R,rfl,l,h⟩
  · have := rd r h; omega
  · exact orig r (List.infix_append_of_infix_right h)
  · by_contra! bad
    have le := rd (S.sub r List.infix_append_left) l.isInfix
    rw [List.length_append] at bad
    have ans := cross hp (by omega) rp v h (by omega) r l limit
    obtain ⟨Z,ez⟩ := ans
    obtain ⟨Q,eq⟩ := h
    have hin : L++R <:+: A++V := ⟨Z,Q,by rw [← ez,← eq];simp only [List.append_assoc]⟩
    have := orig r hin
    rw [List.length_append] at this
    omega

theorem right (hk : 21 ≤ k) (ra : Thin S 10 A) (rd : Thin S 10 D)
    (limit : A <+: D → D.length ≤ A.length) (guard : P <:+ V++A)
    (rp : S.read p P) (size : 21*p ≤ P.length)
    (orig : Thin S k (V++A)) : Thin S k (V++D) := by
  have g := List.reverse_prefix.mpr guard
  have o : Thin (mirror S) k (V++A).reverse := mirror_thin orig
  rw [List.reverse_append] at g o
  have r : (mirror S).read p P.reverse := by
    change S.read p P.reverse.reverse
    simpa using rp
  have ans : Thin (mirror S) k (D.reverse++V.reverse) :=
    left hk (mirror_thin ra) (mirror_thin rd)
      (fun h => by simpa using limit (List.reverse_suffix.mp h)) g r
      (by simpa using size) o
  intro d U h e
  have hr : (mirror S).read d U.reverse := by
    change S.read d U.reverse.reverse
    simpa using h
  have ee := e.reverse
  rw [List.reverse_append] at ee
  simpa using ans hr ee

variable {m n i : ℕ} {R : ℕ∞} (T : Tower m n 10 0 R)

private theorem as_thin (hn : 110 ≤ n) (h3 : T.IH3At (i+1))
    (h5 : RootOverlap T i) {U : Wd m} (free : T.Free i U) :
    Thin (towerLines T hn h3 h5) 10 U := by
  rintro _ W ⟨a,ha,rfl,f⟩ h
  exact Nat.le_of_lt (Sec72.Free.bnd (rt_rot T h3) ha ((tfree_iff T i _).mp free) W h f)

/-- Replace the right edge and then the left one, using old IH 12 twice.
Only the original word needs two guards. -/
theorem normalize (hn : 110 ≤ n) (hi : (i : ℕ∞) ≤ R) (h7 : T.H7) (h12 : T.H12 0)
    (h3 : T.IH3At (i+1)) (h5 : RootOverlap T i)
    (h9 : ∀ A u, A ∈ T.Can i → u <:+: A → u ≠ [] → FreeGroup.mk u ∉ T.N i)
    {A U P b : Wd m} (hA : A ∈ T.Can i) (hin : U <:+: A)
    (hb : b ∈ Rt T (i+1)) (hf : FracPower b P) (sz : P.length = 21*b.length)
    (pre : P <+: U) (suf : P <:+ U) (len : 2*P.length ≤ U.length)
    (hk : 21 ≤ k) (bound : Bounded T (i+1) k U) :
    Bounded T (i+1) k (T.can i U) := by
  let S := towerLines T hn h3 h5
  have hp := (rt_prim T h3 _ hb).length_pos
  have r : S.read b.length P := ⟨b,hb,rfl,hf⟩
  have src : Thin S k U := by
    rintro _ W ⟨a,ha,rfl,f⟩ h
    exact bound a W ha f h
  have short : ∀ {X}, T.Free i X → Thin S 10 X := fun f =>
    as_thin T hn h3 h5 f
  have hs := T.sideFree_zero i h3
  obtain ⟨L,Rr,e⟩ := hin
  obtain ⟨H,D,F,t,e₁,e₂⟩ := h12 i hi A (L++U) hA ⟨Rr,e⟩
  obtain ⟨fd,_,ff⟩ := hs D [] F t
  have df := T.triAt_cls t
  rw [T.cls_nil,mul_one] at df
  have middle : ∃ M, H=L++M ∧ U=M++D := by
    rcases List.append_eq_append_iff.mp e₁ with h|⟨Z,_,ed⟩
    · exact h
    have := short fd r (suf.isInfix.trans (show U <:+: D from ⟨Z,[],by rw [List.append_nil,ed]⟩))
    omega
  obtain ⟨M,rfl,rfl⟩ := middle
  have cand : L ++ (M++F) ∈ T.Can i := by
    have h := T.can_mem i hi (L++(M++D))
    rw [e₂,List.append_assoc] at h
    exact h
  have limit : D <+: F → F.length ≤ D.length := by
    rintro ⟨Z,ez⟩
    by_cases h : Z = []
    · rw [← ez,h,List.append_nil]
    have zi : Z <:+: L++(M++F) :=
      ⟨L++M++D,[],by rw [← ez,List.append_nil]; simp only [List.append_assoc]⟩
    have zc : T.cls i Z = 1 := by
      rw [← ez,T.cls_append] at df
      exact mul_left_cancel (df.symm.trans (mul_one _).symm)
    exact (h9 _ Z cand zi h ((T.cls_eq_one_iff i Z).mp zc)).elim
  have mid : Thin S k (M++F) := right hk (short fd) (short ff) limit suf r sz.ge src
  have pp : P <+: M++F := by
    have x : D <:+ M++D := List.suffix_append _ _
    have y : D.length ≤ P.length := by
      by_contra! bad
      have := short fd r (List.suffix_of_suffix_length_le suf x bad.le).isInfix
      omega
    rw [List.length_append] at len
    exact (List.prefix_of_prefix_length_le pre (List.prefix_append M D)
      (by omega)).trans (List.prefix_append M F)
  obtain ⟨B,G,W,s,e₃,e₄⟩ := T.ih12_suffix h7 h12 (i := i)
    (by rw [Nat.add_zero];exact hi) cand (List.suffix_append _ _)
  obtain ⟨_,fb,fg⟩ := hs [] B G s
  have bg := T.triAt_cls s
  rw [T.cls_nil,one_mul] at bg
  have eq : T.can i (M++D) = T.can i (M++F) := by
    apply (T.cls_eq_iff hi).mp
    rw [T.cls_append,T.cls_append,df]
  have can := T.can_mem i hi (M++F)
  rw [e₄] at can
  have lim : B <:+ G → G.length ≤ B.length := by
    rintro ⟨Z,ez⟩
    by_cases h : Z = []
    · rw [← ez,h,List.nil_append]
    have zi : Z <:+: G++W := ⟨[],B++W,by rw [← ez];simp [List.append_assoc]⟩
    have zc : T.cls i Z = 1 := by
      rw [← ez,T.cls_append] at bg
      exact mul_right_cancel (bg.symm.trans (one_mul _).symm)
    exact (h9 _ Z can zi h ((T.cls_eq_one_iff i Z).mp zc)).elim
  rw [e₃] at pp mid
  have ans : Thin S k (G++W) := left hk (short fb) (short fg) lim pp r sz.ge mid
  rw [eq,e₄]
  intro a v ha hv hh
  exact ans (d := a.length) ⟨a,ha,rfl,hv⟩ hh

end Burnside253.Inside
end

-- Burnside253/InsideCut
section
-- SPDX-License-Identifier: GPL-3.0-only
-- December 2026. The final power transfer follows Burnside253.Cyclic.


/-! # Choosing a cut inside a long reading

After cyclic descent one may rotate the primitive root. A cut with 21
current periods on each side suffices to remove the extra ten in the
domain of the two-row hypothesis. -/

namespace Burnside253.Inside
open BurnsideOdd BurnsideOdd.S72 BurnsideOdd.S72c
variable {m n i k : ℕ} {R : ℕ∞} (T : Tower m n 10 0 R)

private theorem turn_inside {A P : Wd m} (hs : FracPower A (P++P))
    (ha : 0 < A.length) (hp : P.length ≤ A.length) :
    ∃ j, P <+: A.rotate j ∧ P <:+ A.rotate j := by
  obtain ⟨q,N,hq⟩ := S44b.frac_prefix_rot ha hs
  have pair : P++P <+: A.rotate q ++ A.rotate q := by
    rw [← S41.pow_two (A.rotate q)]
    apply S44b.prefix_pow_comparable hq (List.prefix_refl _)
    rw [length_flatten_replicate,List.length_rotate,List.length_append]
    omega
  obtain ⟨M,hm⟩ := List.prefix_of_prefix_length_le
    ((List.prefix_append _ _).trans pair) (List.prefix_append _ _) (by simpa using hp)
  refine ⟨q+P.length,?_⟩
  rw [← List.rotate_rotate, ← hm,List.rotate_append_length_eq]
  refine ⟨?_,List.suffix_append _ _⟩
  obtain ⟨Z,hz⟩ := pair
  rw [← hm] at hz
  simp only [List.append_assoc] at hz
  have e := List.append_cancel_left hz
  have h : P <+: M++P++M := ⟨Z,by rw [e,List.append_assoc]⟩
  exact List.prefix_of_prefix_length_le h (List.prefix_append _ _) (by simp)

theorem guard_or_small (h3 : T.IH3At (i+1)) {a : Wd m} (ha : Primitive a)
    (hne : FreeGroup.mk a ^ n ∉ relN T.Rel (i+1)) :
    (∀ N, Bounded T (i+1) 42 (List.replicate N a).flatten) ∨
    ∃ (j : ℕ) (b P : Wd m), b ∈ Rt T (i+1) ∧ FracPower b P ∧
      P.length = 21*b.length ∧ P <+: a.rotate j ∧ P <:+ a.rotate j := by
  by_cases small : ∀ N, Bounded T (i+1) 42 (List.replicate N a).flatten
  · exact .inl small
  unfold Bounded at small
  push Not at small
  obtain ⟨N,b,u,hb,f,h,l⟩ := small
  have pb := rt_prim T h3 _ hb
  have lt : u.length < a.length + b.length := by
    by_contra! bad
    obtain ⟨c,s,e⟩ := fw_power pb (ne_nil_of_pow_not_mem hne) f h bad
    apply hne
    rw [e]
    exact pow_mem_of_root le_rfl (rt_rot T h3 _ hb c)
  obtain ⟨q,p⟩ := S44.rot_pow_prefix pb.length_pos f l.le
  let P := (List.replicate 21 (b.rotate q)).flatten
  have len : P.length = 21*b.length := by
    unfold P; rw [length_flatten_replicate,List.length_rotate]
  have full : P ++ P <+: u := by
    unfold P; rw [← flatten_replicate_add]; exact p
  have r := S44.frac_infix f ((List.prefix_append _ _).trans full).isInfix
  obtain ⟨j,pre,suf⟩ := turn_inside (A := a) (P := P)
    ⟨N,full.isInfix.trans h⟩ ha.length_pos (by omega)
  exact .inr ⟨j,b,P,hb,r,len,pre,suf⟩

/-- Old IH 11 provides the actual occurrences used for all large powers. -/
private theorem family (h11 : T.H11) (hi : (i : ℕ∞) ≤ R)
    {a : Wd m} (ha : Primitive a) (hne : FreeGroup.mk a ^ n ∉ relN T.Rel (i+1))
    (hw : ∃ W ∈ T.Can i, (List.replicate 10 a).flatten <:+: W) :
    ∀ N, 10 ≤ N → ∃ W ∈ T.Can i, (List.replicate N a).flatten <:+: W := by
  obtain ⟨W,hW,L,Q,rfl⟩ := hw
  have red : FreeGroup.IsReduced (a++a) := by
    rw [← S41.pow_two]
    exact (T.mem_can_isReduced hi hW).infix
      ((S41.pow_prefix_pow a (by decide : 2 ≤ 10)).isInfix.trans (List.infix_append L _ Q))
  have fresh : ∀ j, j ≤ i → (List.replicate n a).flatten ∉ T.Rel j := by
    intro j hj h
    apply hne
    rw [← Tower.mk_flatten_replicate]
    exact Subgroup.subset_normalClosure (Set.mem_image_of_mem _ ⟨j,by omega,h⟩)
  intro N hN
  exact ⟨_, h11 i hi _ _ _ _ _ ha red fresh hW hW N hN,L,Q,rfl⟩

/-- Keep an arbitrary bound k ≥ 52 after one choice of phase, with the
same two ends for all powers. The statement holds already for N ≥ 10. -/
theorem seam (hn : 110 ≤ n) (h7 : T.H7) (h11 : T.H11) (h12 : T.H12 0)
    (hi : ((i+1 : ℕ) : ℕ∞) ≤ R) (h5 : RootOverlap T i)
    (h9 : ∀ A u, A ∈ T.Can i → u <:+: A → u ≠ [] → FreeGroup.mk u ∉ T.N i)
    (hk : 52 ≤ k) {a : Wd m} (ha : Primitive a)
    (hne : FreeGroup.mk a ^ n ∉ relN T.Rel (i+1))
    (hw : ∃ W ∈ T.Can i, (List.replicate 10 a).flatten <:+: W)
    (hbd : ∀ N, Bounded T (i+1) k (List.replicate N a).flatten) :
    ∃ (j : ℕ) (L U : Wd m), ∀ N, 10 ≤ N →
      T.can i (List.replicate (N+20) (a.rotate j)).flatten =
        L ++ (List.replicate N (a.rotate j)).flatten ++ U ∧
      Bounded T (i+1) k (L ++ (List.replicate N (a.rotate j)).flatten ++ U) := by
  have h3 := T.ih3At (by omega : 1 ≤ i+1) hi
  rcases guard_or_small T h3 ha hne with sm|⟨j,b,P,hb,hf,size,pre,suf⟩
  · obtain ⟨L,U,h⟩ := controlled_ends T h7 h11 h12 hi ha hne hw (by decide : 32 ≤ 42) sm
    refine ⟨0,L,U,?_⟩
    intro N hN
    rw [List.rotate_zero]
    exact ⟨(h N hN).1, fun x v hx f occ => Nat.le_trans ((h N hN).2.2 x v hx f occ)
      (Nat.mul_le_mul_right _ hk)⟩
  have hne' : FreeGroup.mk (a.rotate j) ^ n ∉ relN T.Rel (i+1) :=
    fun h => hne (conj_pow_mem (conj_rot a j) h)
  have ha' := L515.primitive_rotate ha j
  have fam := family T h11 (rk_pred hi) ha hne hw
  obtain ⟨W,hW,hsub⟩ := fam 11 (by decide)
  have hw' : ∃ W ∈ T.Can i, (List.replicate 10 (a.rotate j)).flatten <:+: W :=
    ⟨_,hW,(rotation_infix a j 10).trans hsub⟩
  have bd : ∀ N, Bounded T (i+1) k (List.replicate N (a.rotate j)).flatten :=
    fun N => bounded_infix (hbd (N+1)) (rotation_infix a j N)
  obtain ⟨L,U,h⟩ := controlled_ends T h7 h11 h12 hi ha' hne' hw' (by omega) bd
  refine ⟨j,L,U,?_⟩
  intro N hN
  refine ⟨(h N hN).1,?_⟩
  rw [← (h N hN).1]
  obtain ⟨V,hV,occ⟩ := family T h11 (rk_pred hi) ha' hne' hw' (N+20) (by omega)
  have start := S41.pow_prefix_pow (a.rotate j) (by omega : 1 ≤ N+20)
  rw [S41.pow_one] at start
  have stop : a.rotate j <:+ (List.replicate (N+20) (a.rotate j)).flatten :=
    ⟨(List.replicate (N+19) (a.rotate j)).flatten,Sec72.flatten_replicate_succ _ _ |>.symm⟩
  have len := pre.length_le
  exact normalize T hn (rk_pred hi) h7 h12 h3 h5 h9 hV occ hb hf size
    (pre.trans start) (suf.trans stop)
    (by rw [length_flatten_replicate]; exact Nat.mul_le_mul (by omega) len)
    (by omega) (bd _)


/-- Only genuine old normalized powers need to have the two-row property.
The extra slot k+10 is not used. -/
def Rows (i k : ℕ) : Prop :=
  ∀ (a L U : Wd m), Primitive a → FreeGroup.mk a ^ n ∉ relN T.Rel (i+1) →
    (∀ N, 10 ≤ N → T.can i (List.replicate (N+20) a).flatten =
      L ++ (List.replicate N a).flatten ++ U ∧
      Bounded T (i+1) k (L ++ (List.replicate N a).flatten ++ U)) →
    ∃ (P P' : Wd m) (Q : ℕ → Wd m) (s : ℕ), 10 ≤ s ∧ ∀ M, s ≤ M →
      T.can (i+1) (L ++ (List.replicate M a).flatten ++ U) = P ++ Q M ∧
      T.can (i+1) (L ++ (List.replicate (M+1) a).flatten ++ U) = P' ++ Q M

theorem rows_of_two (hi : (i : ℕ∞) ≤ R) {w : ℕ} (le : k ≤ w) (h : TwoRows T i w) :
    Rows T i k := by
  intro a L U ha hne form
  apply h a L U ha hne
  intro N hN
  obtain ⟨eq,bd⟩ := form N hN
  exact ⟨by rw [← eq];exact T.can_mem _ hi _, fun x v hx f occ =>
    Nat.le_trans (bd x v hx f occ) (Nat.mul_le_mul_right _ le)⟩

theorem lift (hi : ((i+1 : ℕ) : ℕ∞) ≤ R) (rows : Rows T i k)
    {a L U : Wd m} (ha : Primitive a)
    (hne : FreeGroup.mk a ^ n ∉ relN T.Rel (i+1))
    (form : ∀ N, 10 ≤ N → T.can i (List.replicate (N+20) a).flatten =
      L ++ (List.replicate N a).flatten ++ U ∧
      Bounded T (i+1) k (L ++ (List.replicate N a).flatten ++ U)) :
    ∃ (P P' : Wd m) (Q : ℕ → Wd m) (M₀ : ℕ), ∀ M, M₀ ≤ M →
      T.can (i+1) (List.replicate M a).flatten = P ++ Q M ∧
      T.can (i+1) (List.replicate (M+1) a).flatten = P' ++ Q M := by
  obtain ⟨P,P',Q,s,hs,hrow⟩ := rows a L U ha hne form
  refine ⟨P,P',fun M => Q (M-20),s+20,?_⟩
  intro M hM
  have red (j : ℕ) (hj : 10 ≤ j) :
      T.can (i+1) (List.replicate (j+20) a).flatten =
      T.can (i+1) (L ++ (List.replicate j a).flatten ++ U) := by
    rw [T.can_succ i hi, (form j hj).1]
  have h1 := red (M-20) (by omega)
  have h2 := red (M-20+1) (by omega)
  rw [show M-20+20=M by omega] at h1
  rw [show M-20+1+20=M+1 by omega] at h2
  rw [h1,h2]
  exact hrow _ (by omega)

/-- IH 13 at i+1 using only the same bound k as in the descent. -/
theorem ih13_of_rows (hn : 110 ≤ n) (h7 : T.H7) (h11 : T.H11) (h12 : T.H12 0)
    (hi : ((i+1 : ℕ) : ℕ∞) ≤ R) (h5 : RootOverlap T i)
    (h9 : ∀ A u, A ∈ T.Can i → u <:+: A → u ≠ [] → FreeGroup.mk u ∉ T.N i)
    (hk : 52 ≤ k) (desc : ShortPeriod T i k) (rows : Rows T i k) :
    IH13At T (i+1) := by
  intro X hX
  obtain ⟨B, hc, hXB, hb⟩ := desc X hX
  have hB : FreeGroup.mk B ^ n ∉ relN T.Rel (i+1) :=
    fun h => hX (conj_pow_mem hXB h)
  obtain ⟨a,l,ha,hl,hla,hne,hw,hbd⟩ := bounded_root T hc hB hb
  obtain ⟨j,L,U,form⟩ := seam T hn h7 h11 h12 hi h5 h9 hk ha hne hw hbd
  have hne' : FreeGroup.mk (a.rotate j) ^ n ∉ relN T.Rel (i+1) :=
    fun h => hne (conj_pow_mem (conj_rot a j) h)
  obtain ⟨P,P',Q,M₀,hp⟩ := lift T hi rows (L515.primitive_rotate ha j) hne' form
  obtain ⟨Y, -, -, hshape, hcon⟩ := canonical_powers_of_suffix T hi hne' hp
  have hAY : Conj (relN T.Rel (i+1)) (a.rotate j) Y := by
    refine ⟨(FreeGroup.mk P)⁻¹, ?_⟩
    rw [inv_inv]
    exact hcon
  have hXB' : Conj (relN T.Rel (i+1)) X (List.replicate l (a.rotate j)).flatten := by
    rw [hla] at hXB
    exact conj_trans hXB (conj_pow' (conj_rot a j) l)
  have hXY := conj_trans hXB' (conj_pow' hAY l)
  have hY : FreeGroup.mk (List.replicate l Y).flatten ^ n ∉ relN T.Rel (i+1) :=
    fun h => hX (conj_pow_mem hXY h)
  obtain ⟨L', he⟩ := shape_along_multiples (T.can (i+1)) le_rfl hshape hl
  obtain ⟨γ, W, Z, hcan⟩ := shape_of_conj T h7 h11 h12 hi he hY hXB'
  exact ⟨γ, γ, W, Z, _, le_rfl, hcan, hXY⟩

end Burnside253.Inside
end
