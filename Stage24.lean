module
public import Stage07
public import Stage09
public import Stage13
public import Stage14
public import Stage15
public import Stage18
public import Stage19
public import Stage20
public import Stage21
public import Stage22
public import Stage23

@[expose] public section

-- Burnside253/ViewWidth
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! Uniform lower bounds for the images of all visited sites. -/
namespace Burnside253.Incoming
open Descending Adaptive
open Paths (zero)
variable {A B C : Chain} {n : ℤ} {i j t u a b r : ℕ}

theorem width_from_pay (v : Valid A n) (hi : live A i) {l s b : Bool}
    (lb : (n-104)*((entry A i).p:ℤ) < 2*(paySite A i true).F l s b) :
    (n-104)*((entry A i).p:ℤ) < 2*(entry A i).F l s b := by
  have := ((v.table _ hi true).sum l s b).1
  have := pay_band A i true l s b
  simp only [Site.H,site,↓reduceIte] at *
  rw [sub_mul] at lb ⊢
  omega

theorem opposite_width (v : Valid A n) (hi : live A i) (l b : Bool) :
    (n-104)*((entry A i).p:ℤ) < 2*(entry A i).F l (!solve A n i) b := by
  obtain ⟨x,y,w⟩ := v.best hi
  have eq := w.low x w.left y w.right (!solve A n i)
  apply width_from_pay v hi
  have g := pay_good v.toGood hi true
  have s := (g.sum x (solve A n i) y).1
  have r := g.row x l (!solve A n i) y
  have c := g.col l (!solve A n i) y b
  simp only [Site.H] at s
  change (n-104)*((paySite A i true).p:ℤ) < _
  rw [sub_mul]
  omega

namespace PrefixMatch
variable (h : PrefixMatch A B u)
include h

theorem seen_width (v : Valid A n) (w : Valid B n) (fixed : ZeroTest B n)
    (lo : 0 < i) (hi : i < u) (ch : Seen A B n i) (l b : Bool) :
    (n-104)*((entry A i).p:ℤ) < 2*(entry A i).F l (solve A n i) b := by
  rcases ch with head|test
  · have key := opposite_width w (h.liveB lo hi.le) l b
    rw [zero_iff.mpr fixed] at key
    rw [h.read hi,head.1]
    unfold zero at key
    simpa only [Bool.not_false] using
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right (show n-104 ≤ n-104 by omega)
        (Int.natCast_nonneg _)) key
  · obtain ⟨⟨k,s,c⟩,_⟩ := h.test_more lo hi test
    have ha := h.liveA lo hi.le
    apply width_from_pay v ha
    have lb := long_cell (pay_good v.toGood ha true) (cheap_at v.toGood ha true) c l (solve A n i) b
    simp only [Site.H,atSite] at lb
    change (n-104)*((paySite A i true).p:ℤ) < _
    rw [sub_mul]
    by_cases c₀ : (entry A (next i (!true))).p ≤ (paySite A i true).p <;>
      simp only [c₀,↓reduceIte] at lb <;> omega

/-- A request that continues through a shared entry or a change
of its decision rules out every short reading on the resulting side. -/
theorem seen_spread (v : Valid A n) (w : Valid B n) (fixed : ZeroTest B n)
    (lb : 191 ≤ n) (sp : Spread A i) (lo : 0 < i) (hi : i < u)
    (ch : Seen A B n i) (l b : Bool) :
    45*((entry A i).p:ℤ) < (entry A i).F l (solve A n i) b := by
  rcases ch with head|test
  · rw [head.1,h.read hi]
    rw [Spread,h.read hi,h.paidAt hi] at sp
    by_contra! bad
    have eq := (w.forced208 (h.liveB lo hi.le) lb sp bad).1
    rw [zero_iff.mpr fixed] at eq
    contradiction
  · obtain ⟨⟨k,s,c⟩,_⟩ := h.test_more lo hi test
    exact v.long208 (h.liveA lo hi.le) lb sp c l (solve A n i) b

theorem seen_long (v : Valid A n) (w : Valid B n) (fixed : ZeroTest B n)
    (lb : 191 ≤ n) (sp : Spread A i) (lo : 0 < i) (hi : i < u) (ch : Seen A B n i) :
    45*((entry A i).p:ℤ) < Sweep.len A (solve A n) i :=
  h.seen_spread v w fixed lb sp lo hi ch (solve A n (i-1)) (solve A n (i+1))

theorem seen_bound (v : Valid A n) (w : Valid B n) (fixed : ZeroTest B n)
    (lb : 191 ≤ n) (lo : 0 < i) (hi : i < u)
    (ch : Seen A B n i) (l b : Bool)
    (small : (entry A i).F l (solve A n i) b ≤ 46*(entry A i).p)
    (low : ∀ a r, (paySite A i true).F a (solve A n i) r <
      (paySite A i true).F a (!solve A n i) r) : False := by
  rcases ch with head|test
  · rw [head.1,h.paidAt hi] at low
    rw [head.1,h.read hi] at small
    have eq := (w.forced92 (h.liveB lo hi.le) lb small low).1
    rw [zero_iff.mpr fixed] at eq
    contradiction
  · obtain ⟨⟨k,s,c⟩,_⟩ := h.test_more lo hi test
    have key := v.force92 (h.liveA lo hi.le) lb (d:=true) (l:=l) (s:=solve A n i)
      (b:=b) small low k s
    exact c ((key false).trans (key true).symm)

end PrefixMatch
end Burnside253.Incoming
end

-- Burnside253/ViewRepeat
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! Obstruction to a periodic subinterval, including periodicity
observed only after changing the names of the bits. -/
namespace Burnside253.Incoming
open Descending Adaptive
open Paths (zero)
variable {A B C : Chain} {n : ℤ} {i j t u a b r : ℕ}

theorem TestChange.rename (diff : TestChange A B n i) (x : State) :
    TestChange (relabel A x) (relabel B x) n i := by
  obtain ⟨k,s,ne⟩ := diff
  refine ⟨k,swap (x i) s,?_⟩
  rw [mirror_request (relabel_mirror A x),mirror_request (relabel_mirror B x)]
  simp only [swap_swap,swap_none,id_eq]
  exact ne

/-- A request that already differs cannot find three complete
identical blocks before the end of the common part. -/
theorem TestChange.no_blocks (diff : TestChange A B n i)
    (v : Valid A n) (hr : 0 < r)
    (shared : ∀ j, j < 3*r → live A (i+j) ∧ live B (i+j) ∧
      atSite A (i+j) true = atSite B (i+j) true)
    (per : ∀ j, j < 2*r → atSite A (i+(j+r)) true = atSite A (i+j) true) : False := by
  let z := fun j => i+j
  let F := fun j => atSite A (z j) true
  have link : Linked F r := by
    intro j _
    change (entry A (next (z j) true)).p = (entry A (z (j+1))).p ∧
      (entry A (next (z (j+1)) false)).p = (entry A (z j)).p
    simp [z,next,← Nat.add_assoc]
  have good (j) (hj : j < 2*r) : (F j).t.Good n :=
    pay_good v.toGood (shared j (by omega)).1 true
  obtain ⟨l,hl⟩ := segment_at (A:=A) (d:=true) z F 0 (3*r)
    (fun _ _ _ => rfl) (fun j _ hj => ⟨(shared j (by omega)).1,rfl⟩)
  obtain ⟨m,hm⟩ := segment_at (A:=B) (d:=true) z F 0 (3*r)
    (fun _ _ _ => rfl) (fun j _ hj => ⟨(shared j (by omega)).2.1,(shared j (by omega)).2.2.symm⟩)
  obtain ⟨k,s,ne⟩ := diff
  apply ne
  change request n (walk A (z 0) true) k s = request n (walk B (z 0) true) k s
  rw [hl,hm]
  exact independent hr per link good l m k s

namespace PrefixMatch
variable (h : PrefixMatch A B u)
include h

theorem shared_relabel (x : State) (lo : 0 < i) (hi : i < u) :
    live (relabel A x) i ∧ live (relabel B x) i ∧
      atSite (relabel A x) i true = atSite (relabel B x) i true := by
  have va := ((relabel_mirror A x).places i).mpr (h.liveA lo hi.le)
  have vb := ((relabel_mirror B x).places i).mpr (h.liveB lo hi.le)
  refine ⟨va,vb,?_⟩
  have cost : (paySite (relabel A x) i true).F = (paySite (relabel B x) i true).F := by
    funext l s b
    rw [(relabel_mirror A x).pay_words va,(relabel_mirror B x).pay_words vb]
    rw [show swap false true = true from rfl,id_eq,h.paidAt hi]
  change Cell.mk (Site.mk (entry (relabel A x) i).p (entry (relabel A x) (i+1)).p
    (paySite (relabel A x) i true).F) (entry (relabel A x) (i-1)).p =
    Cell.mk (Site.mk (entry (relabel B x) i).p (entry (relabel B x) (i+1)).p
    (paySite (relabel B x) i true).F) (entry (relabel B x) (i-1)).p
  simp only [cost,(relabel_mirror A x).periods,(relabel_mirror B x).periods,id_eq,
    h.period (i:=i+1) (by omega),h.period (i:=i-1) (by omega),h.period hi.le]

theorem no_repeat (v : Valid A n) (fixed : ZeroTest B n)
    (lo : 0 < i) (ch : HeadChange A n i)
    (x : State) (start : i ≤ t) (hr : 0 < r) (stop : t+4*r < u)
    (same : (entry A (t+r)).p = (entry A t).p)
    (per : ∀ j, t < j → j+r < t+4*r →
      atSite (relabel A x) (j+r) true = atSite (relabel A x) j true) : False := by
  obtain ⟨a,ha,lt,drop⟩ := drop_between (p:=fun s => (entry A s).p)
    (show t < t+r by omega) same
  have seen := h.seen_all fixed lo ch (show i ≤ a by omega) (by omega)
  have test := (h.seen_next fixed (by omega) (by omega) seen).2.2 drop
  apply (test.rename x).no_blocks (v.relabel x) hr
  · intro j hj
    exact h.shared_relabel x (by omega) (by omega)
  · intro j hj
    rw [← Nat.add_assoc]
    exact per _ (by omega) (by omega)

end PrefixMatch
end Burnside253.Incoming
end

-- Burnside253/ViewOutput
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! Consecutive matching in a second indexing of the output.
The cells repeat there, while the first discrepancy was detected
in the original indexing. A change of bit names connects the two tests. -/
namespace Burnside253.Incoming
open Descending Adaptive
open Paths (zero)
variable {A B C : Chain} {n : ℤ} {i j t u a b r : ℕ}

variable {R : ℕ → ℕ → Prop} {c d : ℕ}

def PaidBlock (A C : Chain) (R : ℕ → ℕ → Prop) : Prop :=
  ∀ {i j}, R i j → R (i-1) (j-1) → R (i+1) (j+1) →
    (paySite A i true).F = (paySite C j true).F

theorem Paired.block_cell (p : Paired A C R) (pay : PaidBlock A C R) (mid : R i a)
    (prev : R (i-1) (a-1)) (after : R (i+1) (a+1)) :
    atSite A i true = atSite C a true := by
  change Cell.mk (Site.mk (entry A i).p (entry A (i+1)).p (paySite A i true).F)
    (entry A (i-1)).p = Cell.mk (Site.mk (entry C a).p (entry C (a+1)).p (paySite C a true).F)
    (entry C (a-1)).p
  rw [pay mid prev after,p.period _ _ mid,p.period _ _ prev,p.period _ _ after]


namespace PrefixMatch
variable (h : PrefixMatch A B u) (fixed : ZeroTest B n)
    (head : HeadChange A n i) (lo : 0 < i)
    (p : Paired (relabel A (solve A n)) C R) (ord : OrderedPairs R)
    (full : ∀ j, i ≤ j → j < u → ∃ t, R j t)
include h fixed head lo p ord full

theorem follow (start : i ≤ t) (hit : R t a) (ok : t+d < u) :
    R (t+d) (a+d) := by
  induction d with
  | zero => exact hit
  | succ d ih =>
    have before := ih (by omega)
    have seen := h.seen_all fixed lo head (show i ≤ t+d by omega) (by omega)
    have snd := (h.seen_next fixed (show 0 < t+d by omega) (show t+d+1 < u by omega) seen).1
    obtain ⟨v,hv⟩ := full (t+d+1) (by omega) ok
    by_contra bad
    exact snd (((relabel_mirror A (solve A n)).silent_iff
      (p.places _ _ before).1 true).mp (p.silent_gap (d:=true) ord before hv bad))

theorem range (start : i ≤ t) (hit : R t a) (last : R b c) (stop : b < u) (le : a ≤ c) :
    t+(c-a) = b := by
  have tb : t ≤ b := le_of_not_gt fun gt => le.not_gt ((ord _ _ _ _ last hit).mp gt)
  have pair := h.follow fixed head lo p ord full start hit (show t+(b-t) < u by omega)
  rw [Nat.add_sub_of_le tb] at pair
  have := (p.unique _ _ _ _ pair last).mp rfl
  omega

theorem block (first : R i a) (last : R b c) (stop : b < u)
    (low : a ≤ j) (high : j ≤ c) : ∃ t, i ≤ t ∧ t < u ∧ R t j := by
  have eq := h.range fixed head lo p ord full le_rfl first last stop (by omega)
  have hit := h.follow fixed head lo p ord full le_rfl first (show i+(j-a) < u by omega)
  rw [Nat.add_sub_of_le low] at hit
  exact ⟨_,by omega,by omega,hit⟩

theorem block_limit (v : Valid A n) (pay : PaidBlock (relabel A (solve A n)) C R) (start : i ≤ t) (hit : R t a)
    (last : R b c) (stop : b < u) (per : Repeated C a (a+4*r) r) :
    c < a+4*r := by
  by_contra! short
  have hr := per.pos
  have eq := h.range fixed head lo p ord full start hit last stop (by omega)
  have align (j : ℕ) (hj : j ≤ 4*r) := h.follow fixed head lo p ord full start hit
    (show t+j < u by omega)
  have cells (j : ℕ) (lj : 0 < j) (hj : j < 4*r) :
      atSite (relabel A (solve A n)) (t+j) true = atSite C (a+j) true := by
    apply p.block_cell pay (align _ hj.le)
    · rw [show t+j-1 = t+(j-1) by omega,show a+j-1 = a+(j-1) by omega]
      exact align _ (by omega)
    · rw [Nat.add_assoc,Nat.add_assoc]
      exact align _ hj
  apply h.no_repeat v fixed lo head (solve A n) start hr (by omega)
  · have e := p.period _ _ (align r (by omega))
    have f := p.period _ _ hit
    rw [(relabel_mirror A (solve A n)).periods] at e f
    exact e.trans ((per.per a le_rfl (by omega)).trans f.symm)
  · intro j lj hj
    have l := cells (j-t) (by omega) (by omega)
    have z := cells (j+r-t) (by omega) (by omega)
    rw [Nat.add_sub_of_le lj.le] at l
    rw [Nat.add_sub_of_le (show t ≤ j+r by omega),
      show a+(j+r-t) = a+(j-t)+r by omega] at z
    exact z.trans ((per.cell (by omega) (by omega)).trans l.symm)

end PrefixMatch
end Burnside253.Incoming

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry
open Descending (State Chain)
open Incoming (PaidBlock relabel)
variable {m n k N M : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
  {O Y : Config m} {p q : ℕ → ℕ} {hn : 1 ≤ n} {x : State} {A B : Chain}
  {g : Cube T D hn N p O} {f : Cube T D hn M q Y}

theorem Contact.paidBlock (c : Contact g f x) (h : Records g A) (hf : Records f B) :
    PaidBlock (relabel A x) B (MatchSites N M (g.v x) Y) := by
  intro i j e prev nxt
  funext l s r
  exact c.paid h hf e l s r (fun k => (k prev).elim) (fun k => (k nxt).elim)

end Burnside253.Paths.Track
end

-- Burnside253/ViewNeutral
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! A final place shorter than 63 periods is completely neutral. -/
namespace Burnside253.Incoming
open Descending Adaptive
open Paths (zero)
variable {A B C : Chain} {n : ℤ} {i j t u a b r : ℕ}

def Neutral (A : Chain) (n : ℤ) (i : ℕ) : Prop :=
  solve A n i = false ∧ ∀ k b, request n (walk A i true) k b = !b

theorem Valid.short_end (v : Valid A n) (hn : 191 ≤ n) (hi : live A i)
    (last : i = A.length) (short : (entry A i).F false false false < 63*(entry A i).p) :
    Neutral A n i := by
  have g := pay_good v.toGood hi true
  have flatA := paid_of_flat (v.endpoint i hi true (by simp [live,next,last]))
  have short : (paySite A i true).F false false false < 63*(paySite A i true).p := by
    have := pay_band A i true false false false
    simp only [site,↓reduceIte] at this
    change _ < (63:ℤ)*(entry A i).p
    omega
  have low (l b : Bool) : (paySite A i true).F l false b < 84*(paySite A i true).p := by
    have q := g.row l false false false
    change (paySite A i true).F false false false < 63*(paySite A i true).p at short
    cases b
    · omega
    rw [← flatA]
    omega
  have H := mul_le_mul_of_nonneg_right hn (Int.natCast_nonneg (paySite A i true).p)
  have eq (k : ℕ) (s b : Bool) :
      (atSite A i true).calc.pass n (phase (atSite A i true) k) s b = !s := by
    rw [force_column (s:=false) g]
    · cases s <;> rfl
    · intro _
      change (paySite A i true).F false false false < 63*(paySite A i true).p at short
      have := low false b
      have := low true b
      change (paySite A i true).F _ _ _ + (paySite A i true).F _ _ _ ≤ (n-44)*(paySite A i true).p
      cases b
      · rw [sub_mul];omega
      rw [← flatA,sub_mul];omega
    · intro _ l
      have := low l b
      change 2*(paySite A i true).F _ _ _ ≤ (n-20)*(paySite A i true).p
      rw [sub_mul];omega
  have req (k : ℕ) (b : Bool) : request n (walk A i true) k b = !b := by
    rw [walk_eq hi,request]
    rw [eq,eq,ite_eq_left rfl]
  have chosen := v.accepted hi true
  rw [req] at chosen
  exact ⟨by simpa using chosen,req⟩

private theorem zero_optimal {L S : SetB} {t u : Site} {y : Bool}
    (hy : S y = true) (same : ∀ b s r, t.F b s false = u.F b s r) (s : Bool) :
    optimal t L (fun b => !b) s ↔ optimal u L S s := by
  constructor
  · rintro ⟨l,r,ll,rr,low⟩
    have er : r = false := by simpa using rr
    subst r
    refine ⟨l,y,ll,hy,?_⟩
    intro a ha z _ d
    rw [← same,← same]
    exact low _ ha false rfl d
  · rintro ⟨l,r,ll,rr,low⟩
    refine ⟨l,false,ll,rfl,?_⟩
    intro a ha z hz d
    have ez : z = false := by simpa using hz
    subst z
    rw [same _ _ r,same _ _ y]
    exact low _ ha _ hy d

namespace PrefixMatch
variable (h : PrefixMatch A B u)
    (col : ∀ l s, (entry A u).F l s false = (entry B u).F l s false)
    (lin : linearly A) (lin' : linearly B)
include h col

theorem end_left (lin : linearly A) (lin' : linearly B) :
    flat (site A u false) ↔ flat (site B u false) := by
  constructor
  · intro e
    apply linear_flat lin' h.lastB
    intro s
    change (entry B u).F false s false = (entry B u).F true s false
    rw [← col,← col]
    exact e false s
  · intro e
    apply linear_flat lin h.lastA
    intro s
    change (entry A u).F false s false = (entry A u).F true s false
    rw [col,col]
    exact e false s

variable (paid : ∀ l s, (paySite A u true).F l s false = (paySite B u true).F l s false)
    (flatB : flat (site B u true)) (off : Neutral A n (u+1))
include paid flatB off

omit col in
theorem neutral_last (k : ℕ) (s : Bool) :
    request n (walk A u true) k s = request n (walk B u true) k s := by
  have bit := h.shared_test paid n k s
  rw [walk_eq h.lastA,walk_eq h.lastB,request_flat (c:=atSite B u true) (paid_of_flat flatB)]
  have same := calc_flat (n:=n) (c:=atSite B u true) (paid_of_flat flatB) (phase (atSite B u true) k) s
  rw [← same,← bit,request,show next u true = u+1 from rfl,off.2]
  cases (atSite A u true).calc.pass n (phase (atSite A u true) k) s false <;>
    cases (atSite A u true).calc.pass n (phase (atSite A u true) k) s true <;> decide

omit col in
theorem neutral_ray (lo : 0 < i) (hi : i ≤ u) (k : ℕ) (s : Bool) :
    request n (walk A i true) k s = request n (walk B i true) k s := by
  induction hi using Nat.decreasingInduction generalizing k s with
  | self => exact h.neutral_last paid flatB off k s
  | of_succ i hi ih =>
    rw [walk_eq (h.liveA lo (by omega)),walk_eq (h.liveB lo (by omega)),
      h.cell (by omega),request,request,show next i true = i+1 from rfl,ih (by omega)]


include lin lin'

theorem neutral_step (w : Valid B n)
    (tie : ∀ L R S, (entry A u).tie L R = (entry B u).tie L S)
    (lo : 0 < i) (hi : i ≤ u) : step A n zero i = step B n zero i := by
  have flats (t : ℕ) (le : t ≤ u) :
      flat (site A t false) ↔ flat (site B t false) := by
    rcases le.eq_or_lt with rfl|lt
    · exact h.end_left col lin lin'
    simp only [flat,site,h.read lt]
  have left : allow A n zero i false = allow B n zero i false := by
    have prev : next i false < u := by simp [next];omega
    have sil : silent A i false ↔ silent B i false := by
      have liveEq : live A (next i false) ↔ live B (next i false) := by
        have := h.lastA.2
        have := h.lastB.2
        unfold live;omega
      have nxt : flat (site A (next i false) true) ↔ flat (site B (next i false) true) := by
        simp only [flat,site,h.read prev]
      simp only [silent,liveEq,flats i hi,Bool.not_false,nxt]
    funext b
    simp only [allow_zero,sil,h.period hi,h.period prev.le,h.left prev]
  rcases hi.eq_or_lt with rfl|lt
  · have right : allow A n zero i true = fun b => !b := by
      funext b
      simp only [allow_zero,show next i true = i+1 from rfl,off.2,ite_self]
    let L := allow B n zero i false
    let S := allow B n zero i true
    obtain ⟨y,hy⟩ := w.nonempty zero i true
    have same (b s r) : (entry A i).F b s false = (entry B i).F b s r := by
      rw [col]
      cases r
      · rfl
      exact flatB _ _
    have same' (b s r) : (paySite A i true).F b s false = (paySite B i true).F b s r := by
      rw [paid]
      cases r
      · rfl
      exact paid_of_flat flatB _ _
    have opt := zero_optimal (t:=site A i true) (u:=site B i true) (L:=L) (S:=S) hy same
    have opt' := zero_optimal (L:=L) (S:=S) hy same'
    have e := tie L (fun b => !b) S
    simp only [step,h.lastA,h.lastB,↓reduceIte,left,right]
    change pick _ L (fun b => !b) (basis A i L (fun b => !b)) = pick _ L S (basis B i L S)
    simp only [basis,e,pick,opt,opt']
    rfl
  · have right : allow A n zero i true = allow B n zero i true := by
      have l : live A (next i true) := h.liveA (Nat.succ_pos i) lt
      have r : live B (next i true) := h.liveB (Nat.succ_pos i) lt
      have sil : silent A i true ↔ silent B i true := by
        have nxt : flat (site A i true) ↔ flat (site B i true) := by
          simp only [flat,site,h.read lt]
        simp only [silent,l,r,Bool.not_true,nxt,flats (next i true) lt]
      funext b
      simp only [allow_zero,sil,h.period hi,h.period (i:=next i true) lt,
        h.neutral_ray paid flatB off (i:=next i true) (Nat.succ_pos i) lt]
    simp only [step,h.liveA lo lt.le,h.liveB lo lt.le,↓reduceIte,left,right,pick,
      optimal,basis,site,h.paidAt lt,h.read lt]

end PrefixMatch
end Burnside253.Incoming
end

-- Burnside253/ViewCount
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! Eight translates cannot fit after a first change.  The ordinary
request bounds the covered part. On the remaining part only one
original index can still be matched. -/
namespace Burnside253.Incoming
open Descending Adaptive
open Paths (zero)
variable {A B C : Chain} {n : ℤ} {i j t u a b r : ℕ}

variable {R : ℕ → ℕ → Prop} {c d : ℕ}

theorem PrefixMatch.seen72 (h : PrefixMatch A B u) (v : Valid A n) (w : Valid B n)
    (fixed : ZeroTest B n) (lb : 191 ≤ n) (lo : 0 < i) (hi : i < u) (ch : Seen A B n i)
    (low : ∀ l b, (entry A i).F l (solve A n i) b ≤ 72*(entry A i).p) : False := by
  rcases ch with head|test
  · rw [head.1,h.read hi] at low
    have eq := (w.forced72 (h.liveB lo hi.le) (by omega) low).1
    rw [zero_iff.mpr fixed] at eq
    contradiction
  obtain ⟨⟨k,s,c⟩,_⟩ := h.test_more lo hi test
  have key := v.force72 (h.liveA lo hi.le) (by omega) (d:=true) (s:=solve A n i) low k s
  exact c ((key false).trans (key true).symm)

def Thick (C : Chain) (j : ℕ) : Prop :=
  (¬ ∀ l b, (entry C j).F l false b ≤ 72*((entry C j).p:ℤ)) ∧
  ∀ l b, (entry C j).F l false b ≤ 46*((entry C j).p:ℤ) →
    (∀ y z, (paySite C j true).F y false z < (paySite C j true).F y true z) → False

theorem Repeated.thick_iff (p : Repeated C a b r) (lo : a < j) (hi : j+r < b) :
    Thick C (j+r) ↔ Thick C j := by
  unfold Thick
  have pay : paySite C (j+r) true = paySite C j true := congrArg Cell.t (p.cell lo hi)
  rw [p.eq j lo hi,pay]

/-- Only sites of the second list that have no first-list source
are required to be small when the corresponding bits are put back. -/
def Returned (C : Chain) (R : ℕ → ℕ → Prop) (a b : ℕ) : Prop :=
  ∀ j, live C j → a < j → j < b → (∀ i, ¬R i j) →
    (∃ i t, R i t ∧ t ≤ j+1 ∧ j ≤ t+1) ∧ ¬Thick C j

theorem Returned.near (h : Returned C R a b) (on : live C j) (lo : a < j) (hi : j < b) :
    ∃ i t, R i t ∧ t ≤ j+1 ∧ j ≤ t+1 := by
  by_cases m : ∃ i, R i j
  · obtain ⟨i,v⟩ := m
    exact ⟨i,j,v,by omega,by omega⟩
  exact (h _ on lo hi (not_exists.mp m)).1

theorem Returned.hit (h : Returned C R a b) (on : live C j) (lo : a < j) (hi : j < b) (w : Thick C j) :
    ∃ i, R i j := by
  by_contra! bad
  exact (h _ on lo hi bad).2 w

namespace PrefixMatch
variable (h : PrefixMatch A B u) (fixed : ZeroTest B n)
    (head : HeadChange A n i) (lo : 0 < i)
    (p : Paired (relabel A (solve A n)) C R) (ord : OrderedPairs R)
    (full : ∀ j, i ≤ j → j < u → ∃ t, R j t)
include h fixed head lo p

theorem thick_image (v : Valid A n) (w : Valid B n) (lb : 191 ≤ n)
    (pay : PaidBlock (relabel A (solve A n)) C R)
    (start : i ≤ t) (stop : t < u) (mid : R t a)
    (prev : R (t-1) (a-1)) (nxt : R (t+1) (a+1)) : Thick C a := by
  have seen := h.seen_all fixed lo head start stop
  have per := p.period _ _ mid
  rw [(relabel_mirror A (solve A n)).periods] at per
  have table (l b : Bool) : (entry C a).F l false b =
      (entry A t).F (swap (solve A n (t-1)) l) (solve A n t) (swap (solve A n (t+1)) b) := by
    rw [← p.table mid l false b (fun f => (f prev).elim) (fun f => (f nxt).elim),
      relabel_entry (p.places _ _ mid).1]
    change (entry A t).F _ (swap _ false) _ = _
    have eq (x : Bool) : swap x false = x := by cases x <;> rfl
    rw [eq]
  constructor
  · intro low
    apply h.seen72 v w fixed lb (by omega) stop seen
    intro l b
    have x := low (swap (solve A n (t-1)) l) (swap (solve A n (t+1)) b)
    rw [←per,table,swap_swap,swap_swap] at x
    exact x
  intro l b low all
  rw [←per,table] at low
  apply h.seen_bound v w fixed lb (by omega) stop seen _ _ low
  intro e f
  have z := all (swap (solve A n (t-1)) e) (swap (solve A n (t+1)) f)
  rw [←pay mid prev nxt,(relabel_mirror A (solve A n)).pay_words (p.places _ _ mid).1,
    (relabel_mirror A (solve A n)).pay_words (p.places _ _ mid).1] at z
  have sf (x : Bool) : swap x false = x := by cases x <;> rfl
  have st (x : Bool) : swap x true = !x := by cases x <;> rfl
  change (paySite A t true).F (swap (solve A n (t-1)) (swap (solve A n (t-1)) e))
    (swap (solve A n t) false) (swap (solve A n (t+1)) (swap (solve A n (t+1)) f)) <
    (paySite A t true).F (swap (solve A n (t-1)) (swap (solve A n (t-1)) e))
    (swap (solve A n t) true) (swap (solve A n (t+1)) (swap (solve A n (t+1)) f)) at z
  simpa only [swap_swap,sf,st] using z

include ord full

theorem no_eight (v : Valid A n) (w : Valid B n) (lb : 191 ≤ n)
    (pay : PaidBlock (relabel A (solve A n)) C R)
    (first : R i c) (earlier : c ≤ a) (last : ∀ t b, R t b → t ≤ u)
    (back : Returned C R a (a+7*r)) (endOn : live C (a+7*r))
    (per : Repeated C a (a+7*r) r) : False := by
  have hr := per.pos
  have live' (j) (l : a ≤ j) (d : j ≤ a+7*r) : live C j :=
    ⟨per.start.trans_le l,d.trans endOn.2⟩
  have small : Repeated C a (a+4*r) r :=
    ⟨per.start,hr,fun _ l _ => per.per _ l (by omega),fun _ l _ => per.eq _ l (by omega)⟩
  have final (z j) (e : R z j) (high : a+4*r ≤ j) : z = u := by
    rcases (last _ _ e).eq_or_lt with eq|lt
    · exact eq
    obtain ⟨t,l,_,s⟩ := h.block fixed head lo p ord full first e lt earlier (by omega)
    exact ((h.block_limit fixed head lo p ord full v pay l s e lt small).not_ge high).elim
  obtain ⟨s,x,sx,xl,xh⟩ := back.near (live' (a+4*r+1) (by omega) (by omega)) (by omega) (by omega)
  obtain ⟨t,y,ty,yl,yh⟩ := back.near (live' (a+7*r-1) (by omega) (by omega)) (by omega) (by omega)
  have su := final _ _ sx (by omega)
  have tu := final _ _ ty (by omega)
  have xy := (p.unique _ _ _ _ sx ty).mp (su.trans tu.symm)
  have one : r = 1 := by omega
  subst r
  obtain ⟨z,o,zo,ol,oh⟩ := back.near (live' (a+3) (by omega) (by omega)) (by omega) (by omega)
  have zu : z < u := ((ord _ _ _ _ zo sx).mpr (by omega)).trans_eq su
  have hit (j) (l : a ≤ j) (d : j ≤ a+2) :=
    h.block fixed head lo p ord full first zo zu (show c ≤ j by omega) (by omega)
  obtain ⟨k,lk,hk,rk⟩ := hit (a+1) (by omega) (by omega)
  obtain ⟨b,b1,b2,rb⟩ := hit a le_rfl (by omega)
  obtain ⟨e,e1,e2,re⟩ := hit (a+2) (by omega) le_rfl
  have be := h.range fixed head lo p ord full b1 rb re e2 (by omega)
  have bk := h.range fixed head lo p ord full b1 rb rk hk (by omega)
  have key : Thick C (a+1) := by
    apply h.thick_image fixed head lo p v w lb pay lk hk rk
    · rwa [show k-1=b by omega,Nat.add_sub_cancel]
    · rwa [show k+1=e by omega]
  have adv (j : ℕ) (l : a < j) (d : j < a+6) :
      Thick C j → Thick C (j+1) := (per.thick_iff l (by omega)).mpr
  have key2 := adv _ (by omega) (by omega) key
  have key3 := adv _ (by omega) (by omega) key2
  have key4 := adv _ (by omega) (by omega) key3
  obtain ⟨z,hz⟩ := back.hit (live' (a+4) (by omega) (by omega)) (by omega) (by omega) key4
  have eq := final _ _ hz (by omega)
  have := (p.unique _ _ _ _ hz sx).mp (eq.trans su.symm)
  omega

end PrefixMatch
end Burnside253.Incoming
end

-- Burnside253/ViewLast
section
-- SPDX-License-Identifier: GPL-3.0-only




/-! The last mark of an old normalized prefix, read in the full word.
Even when it falls below the indexing threshold, the surviving bar
separates its beginning from every later indexed mark. -/
namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Track
open Square (Bar Span)
variable {m n k N M : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {P Q L U V : Wd m} {O O' : Config m} {p q : ℕ → ℕ}

private theorem index_bar {F : Roots (Fin m × Bool)} {i : ℕ}
    (ix : Index F N p O) (hi : On N i) :
    Bar F O.w (p i) (O.s i) := by
  obtain ⟨u,h,s,d⟩ := ix.label hi
  rw [s,d]
  exact Square.marked_bar h

namespace TailChart
variable (t : TailChart T P L U V) (ix : Index (nextRoots T hn) N p O)
    (iy : Index (nextRoots T hn) M q O')
include t ix

/-- Copy the visible part of the last mark with its left blocker,
then extend on exactly the same line in the second word. -/
theorem last_bar (front : ∀ d, Forward ix d) (ex : O.w = T.can k P) (ey : O'.w = P++Q) (hi : On N N) :
    ∃ I, Bar (nextRoots T hn) O'.w (p N) I ∧ I.start = (O.s N).start ∧
      min L.length (O.s N).stop ≤ I.stop ∧
      ∃ x, (nextRoots T hn).family.current x ∧ x.p = p N ∧ Run O'.w x I.start I.stop ∧
        Run O.w x (O.s N).start (O.s N).stop ∧
        ∃ a, I.start ≤ a ∧ x.clean a ∧ a+45*x.p ≤ (O.s N).stop ∧ a+35*x.p ≤ I.stop ∧
        (a+40*x.p ≤ I.stop ∨ ∀ j, On N j → j < N → (O.s j).stop < a+5*x.p) := by
  have left := (t.reach ix ex hi).1
  have width := ix.width_lower hi
  have same : SamePrefix O.w O'.w L.length := by
    intro i h
    rw [ex,t.target,ey,t.source,List.append_assoc,
      List.getElem?_append_left h,List.getElem?_append_left h]
  have len : L.length ≤ O'.w.length := by
    rw [ey,t.source,List.length_append,List.length_append]
    omega
  have raw : ∃ x, (nextRoots T hn).family.current x ∧ x.p = p N ∧
      Run O.w x (O.s N).start (O.s N).stop ∧
      ∃ a, (O.s N).start ≤ a ∧ a+45*x.p ≤ (O.s N).stop ∧ x.clean a ∧
        (a+50*x.p ≤ (O.s N).stop ∨ ∀ j, On N j → j < N → (O.s j).stop < a+5*x.p) := by
    rcases (front ((O.s N).stop+1)).light N hi (by omega) with full|low
    · obtain ⟨x,c,pn,run,a,lo,up,clean⟩ := full
      exact ⟨x,c,pn,run,a,lo,by omega,clean,.inl (by omega)⟩
    obtain ⟨x,c,pn,run,a,lo,up,clean⟩ := ix.rich45 hi
    refine ⟨x,c,pn,run,a,lo,up,clean,.inr ?_⟩
    intro j hj lt
    have := low _ _ (ix.bar hj) (ix.rich45 hj) (ix.strict hj hi lt).1
    unfold Span.contact at this
    omega
  obtain ⟨x,hx,per,run,a,lo,up,cl,good⟩ := raw
  have last := (t.reach ix ex hi).2
  have vis := (run.restrict (a:=(O.s N).start) (b:=min L.length (O.s N).stop)
    le_rfl (by unfold Span.stop;omega) (min_le_right ..)).copy same (min_le_left ..) len
  obtain ⟨e,le,rr⟩ := extend_right vis (by
    intro i hi
    rw [←same i (by omega)]
    exact run.left i hi)
  have stop : (⟨(O.s N).start,e-(O.s N).start⟩ : Span).stop = e :=
    Nat.add_sub_of_le rr.order
  refine ⟨⟨(O.s N).start,e-(O.s N).start⟩,Bar.of_long ?_ hx per ?_,rfl,by rw [stop];exact le, x,hx,per,?_,run,a,lo,cl,up,?_,?_⟩
  · change 11*p N ≤ e-(O.s N).start
    unfold Span.stop at le
    omega
  · rw [stop]; exact rr
  · rw [stop]; exact rr
  · rw [stop];omega
  · rw [stop];exact good.imp_left (by intro;omega)

include iy

/-- A missing last mark still leaves a maximal bar in the full word.
It reaches the boundary of the common prefix, and less than 11 periods
of it can meet the following mark. -/
theorem last_view [Forward ix L.length] [Forward iy L.length] (front : ∀ d, Forward ix d) (ex : O.w = T.can k P) (ey : O'.w = P++Q) (hi : On N N) :
    (On M N ∧ (O.s N).start = (O'.s N).start ∧ p N = q N) ∨
    ∃ I, Bar (nextRoots T hn) O'.w (p N) I ∧ I.start = (O.s N).start ∧
      L.length ≤ I.stop ∧ I.width < 52*p N ∧
      ∃ a, (O.s N).start ≤ a ∧ a+20*p N ≤ L.length ∧ a+20*p N ≤ (O.s N).stop ∧
        (∀ j, On N j → j < N → (O.s j).stop < a) ∧
        ∀ _ : On M N, a+20*p N < (O'.s N).start := by
  by_cases ok : On M N ∧ (O.s N).start = (O'.s N).start ∧ p N = q N
  · exact .inl ok
  obtain ⟨I,bar,start,room,x,cx,px,rx,orig,a,lo,cl,up,fit,good⟩ := t.last_bar ix front ex ey hi
  have left := (t.reach ix ex hi).1
  have before (j) (hj : On N j) (lt : j < N) : (O.s j).stop < a+10*p N := by
    obtain ⟨_,y,cy,py,ry⟩ := index_bar ix hj
    obtain ⟨l,r⟩ := ix.strict hj hi lt
    by_contra! bad
    have sh := orig.common ry.toReads (l:=(O.s N).start) (r:=(O.s j).stop)
      le_rfl l.le r.le le_rfl
    exact sh.no_clean_left cx cy (ry.distinct orig l r (by omega)).symm
      (by omega) (by omega) cl
  have choice : ∃ c, (O.s N).start ≤ c ∧ c+20*p N ≤ L.length ∧ c+20*p N ≤ (O.s N).stop ∧
      (∀ j, On N j → j < N → (O.s j).stop < c) ∧ x.clean (c+30*p N) ∧ c+30*p N ≤ I.stop := by
    have := (t.reach ix ex hi).2
    rcases good with extra|low
    · exact ⟨a+10*p N,by omega,by omega,by omega,before,
        by rw [show a+10*p N+30*p N=a+40*x.p by omega];exact (x.clean_mul a 40).mpr cl,by omega⟩
    exact ⟨a+5*p N,by omega,by omega,by omega,by rwa [←px],
      by rw [show a+5*p N+30*p N=a+35*x.p by omega];exact (x.clean_mul a 35).mpr cl,by omega⟩
  obtain ⟨c,ca,ca',last,prev,clean,ce⟩ := choice
  have sep (hm : On M N) : c+20*p N < (O'.s N).start := by
    have other := index_bar iy hm
    rcases lt_trichotomy I.start (O'.s N).start with lt|eq|gt
    · have end' := bar.order other lt
      obtain ⟨_,y,cy,py,ry⟩ := other
      by_contra! low
      have h := rx.common ry.toReads (l:=(O'.s N).start) (r:=I.stop)
        lt.le le_rfl le_rfl end'.le
      exact h.no_clean_right cx cy (rx.distinct ry lt end' (by omega))
        (by omega) (by omega) clean
    · exact (ok ⟨hm,start.symm.trans eq,(bar.inject other eq).2⟩).elim
    have h := (other.contact bar gt).2
    unfold Span.contact at h
    have src : O'.w = L++(U++Q) := by rw [ey,t.source,List.append_assoc]
    have shared := (iy.prefix_site ix src (ex.trans t.target) hm (by omega)).2.1
    rw [shared, start] at gt
    exact (lt_irrefl _ gt).elim
  have small : I.width < 52*p N := by
    by_contra! long
    obtain ⟨u,hit,pu,su⟩ := bar.hit long
    obtain ⟨j,hj,sj,_⟩ := iy.locate hit (.inl (by
      rw [Anchors.Full,pu]
      change I = Square.span u at su
      rw [←su]
      exact Marked.of_long bar (by omega)))
    have st : I.start = (O'.s j).start := by rw [su];exact sj.symm
    have ge : N ≤ j := by
      by_contra! lt
      have h : On N j := ⟨hj.1,lt.le⟩
      have copy := (t.all_but_last ix iy ex ey h lt).2.1
      have strict := (ix.strict h hi lt).1
      rw [copy] at strict
      omega
    have hm : On M N := ⟨hi.1,ge.trans hj.2⟩
    have h := sep hm
    have := (iy.le_start hm hj).mp ge
    omega
  refine .inr ⟨I,bar,start,?_,small,c,ca,ca',last,prev,sep⟩
  by_contra! before
  have room' : (O.s N).stop < L.length := by omega
  obtain ⟨on,eq,pn⟩ := t.shared ix iy ex ey hi room'
  exact ok ⟨on,congrArg Span.start eq,pn⟩

theorem last_cases [Forward ix L.length] [Forward iy L.length] (front : ∀ d, Forward ix d) (ex : O.w = T.can k P) (ey : O'.w = P++Q) (hi : On N N) :
    (On M N ∧ (O.s N).start = (O'.s N).start ∧ p N = q N) ∨
    (L.length < (O.s N).start+52*p N ∧
      ∃ a, (O.s N).start ≤ a ∧ a+20*p N ≤ L.length ∧ a+20*p N ≤ (O.s N).stop ∧
        (∀ j, On N j → j < N → (O.s j).stop < a) ∧
        ∀ _ : On M N, a+20*p N < (O'.s N).start) := by
  rcases t.last_view ix iy front ex ey hi with ok|⟨I,_,st,vis,short,sep⟩
  · exact .inl ok
  have := (t.reach ix ex hi).1
  unfold Span.stop at vis
  exact .inr ⟨by omega,sep⟩

theorem last_shared [Forward ix L.length] [Forward iy L.length] (front : ∀ d, Forward ix d) (ex : O.w = T.can k P) (ey : O'.w = P++Q) (hi : On N N)
    (room : (O.s N).start+52*p N ≤ L.length) :
    On M N ∧ (O.s N).start = (O'.s N).start ∧ p N = q N :=
  (t.last_cases ix iy front ex ey hi).resolve_right fun h => room.not_gt h.1

end TailChart
end Burnside253.Paths.Hub
end

-- Burnside253/ViewTail
section
-- SPDX-License-Identifier: GPL-3.0-only




namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Track
open Square (Bar Span)
open Burnside253.Step (withRoots)
open Descending (Chain State entry live site flat)
variable {m n k N M i j t d b r : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {P Q L U V F G a : Wd m} {O O' Y : Config m} {p q v : ℕ → ℕ} {A B C : Chain}
    {g : Cube T (withRoots T) hn N p O} {f : Cube T (withRoots T) hn M q O'}

namespace TailChart
variable (w : TailChart T P L U V) (ix : Index (nextRoots T hn) N p O)
   (iy : Index (nextRoots T hn) M q O') (h : Records g A) (hf : Records f B)
   (ex : O.w = T.can k P) (ey : O'.w = P++Q)
   (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
   (tf : ∀ j, live B j → (entry B j).tie = f.priority listCode j)

include w ix iy h hf ex ey tg tf

theorem all_tables [Forward ix L.length] [Forward iy L.length] (last : On N N) (present : On M N)
    (same : (O.s N).start = (O'.s N).start) (per : p N = q N) :
    Incoming.PrefixMatch A B N := by
  have shared (a : ℕ) (l : 0 < a) (u : a ≤ N) :
      On M a ∧ (O.s a).start = (O'.s a).start ∧ p a = q a := by
    rcases u.eq_or_lt with rfl|lt
    · exact ⟨present,same,per⟩
    obtain ⟨on,e,v⟩ := w.all_but_last ix iy ex ey ⟨l,u⟩ lt
    exact ⟨on,congrArg Span.start e,v⟩
  refine ⟨h.isOn.mpr last,hf.isOn.mpr present,?_,?_⟩
  · intro a l u
    obtain ⟨on,_,v⟩ := shared a l u
    rw [h.period _ (h.isOn.mpr ⟨l,u⟩),hf.period _ (hf.isOn.mpr on),v]
  intro a l u
  obtain ⟨on,_,v⟩ := shared a l u.le
  apply h.entry_of_data hf ⟨l,u.le⟩ on v _ tg tf
  apply g.prefix_vertices f ⟨l,u.le⟩
  intro j hj ja
  obtain ⟨on',eq,r⟩ := shared j hj (by omega)
  have top := (w.reach ix ex (show On N j from ⟨hj,by omega⟩)).1
  have end' : (O.s j).start+p j ≤ L.length := by omega
  have start : (O.s j).start ≤ L.length := by omega
  refine ⟨⟨hj,by omega⟩,on',?_,?_⟩
  · simp only [Config.phase,ex.trans w.target,ey,w.source,← eq,← r,List.take_drop,
      List.append_assoc,List.take_append_of_le_length end']
  · simp only [Config.pre,ex.trans w.target,ey,w.source,← eq,List.append_assoc,
      List.take_append_of_le_length start]

omit w ix iy h hf ex ey tg tf in
private theorem two_tens {Z : Wd m} {I : Span}
    (bar : Bar (nextRoots T hn) Z d I) {a : ℕ} (st : I.start ≤ a) (lg : a+20*d ≤ I.stop) :
    ∃ H c e R : Wd m, Selection.Root T k c ∧ Selection.Root T k e ∧
      Z = H++ten c++[]++ten e++R ∧ H.length = a ∧
      (H++ten c++[]++ten e).length = a+20*d := by
  obtain ⟨H,c,U,hc,lc,lh,s⟩ := Bridge.block (d:=a-I.start) (e:=0) bar (by unfold Span.stop at lg;omega)
  obtain ⟨K,e,R,he,le,lk,z⟩ := Bridge.block (d:=a-I.start+10*d) (e:=0) bar (by unfold Span.stop at lg;omega)
  have m : H++ten c <+: Z := ⟨U,s.symm⟩
  have n : K <+: Z := ⟨ten e++R,by rw [← List.append_assoc];exact z.symm⟩
  have eq : H++ten c = K := by
    rw [List.prefix_iff_eq_take.mp m,List.prefix_iff_eq_take.mp n]
    congr 1
    rw [List.length_append,ten,length_flatten_replicate,lc]
    omega
  rw [← eq] at z
  refine ⟨H,c,e,R,hc,he,by rw [List.append_nil];exact z,by omega,?_⟩
  rw [List.append_nil,eq,List.length_append,ten,length_flatten_replicate,le]
  omega

theorem delayed [Forward ix L.length] [Forward iy L.length] (lb : 191 ≤ n) (fixed : Incoming.ZeroTest B n) (last : On N N)
    (little : L.length < (O.s N).start+52*p N)
    (late' : ∃ a, (O.s N).start ≤ a ∧ a+20*p N ≤ L.length ∧ a+20*p N ≤ (O.s N).stop ∧
        (∀ j, On N j → j < N → (O.s j).stop < a) ∧
        ∀ _ : On M N, a+20*p N < (O'.s N).start) :
    Incoming.solve A n = zero := by
  have short := w.reach ix ex last
  have neutral : Incoming.Neutral A n N := by
    apply h.force_valid.short_end (by exact_mod_cast lb) (h.isOn.mpr last) h.length.symm
    have eq := h.length_at (h.isOn.mpr last) zero
    rw [g.start] at eq
    change Sweep.len A zero N < _
    rw [eq,h.period _ (h.isOn.mpr last)]
    unfold Span.stop at short
    exact_mod_cast (show (O.s N).width < 63*p N by omega)
  funext z
  by_cases yes : live A z
  swap
  · exact Incoming.outside yes _
  refine Descending.descending (A:=A) (P:=fun a => Incoming.solve A n a = zero a) ?_ z yes
  intro a ha ih
  have on := h.isOn.mp ha
  rcases on.2.eq_or_lt with rfl|low
  · exact neutral.1
  rw [Incoming.solve_eq,Incoming.step_congr _ ih]
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero last.1.ne'
  have ha' := on.1
  have hu : On (u+1) u := ⟨by omega,by omega⟩
  have early := w.before_last ix ex hu (by omega)
  have match' := w.tables ix iy h hf ex ey hu early tg tf
  have mks (j : ℕ) (l : 0 < j) (s : j ≤ u) :=
    (w.all_but_last ix iy ex ey (show On (u+1) j from ⟨l,by omega⟩) (by omega)).2
  obtain ⟨a,st,ce,lg,pr,late⟩ := late'
  have ord := g.valid zero
  rw [g.start] at ord
  obtain ⟨H,c,e,R,hc,he,s,lh,le⟩ := two_tens (ord.bar _ last) st lg
  have mark := w.reach ix ex last
  have pre : H++ten c++[]++ten e <+: L := List.prefix_of_prefix_length_le
    (show H++ten c++[]++ten e <+: O.w from ⟨R,s.symm⟩)
    ⟨V,by rw [ex,w.target]⟩ (by omega)
  have sub : L <+: O'.w := ⟨U++Q,by rw [ey,w.source,List.append_assoc]⟩
  obtain ⟨R',s'⟩ := pre.trans sub
  have before := pr _ hu (by omega)
  have on' := hf.isOn.mp match'.lastB
  obtain ⟨cols,ties,tags⟩ := g.barrier_tag_column f hu on' s s'.symm hc he (by omega) mks listCode
  have col (l b) : (entry A u).F l b false = (entry B u).F l b false := by
    rw [h.reading _ match'.lastA,hf.reading _ match'.lastB,cols]
  have flatB : flat (site B u true) := by
    intro l b
    change (entry B u).F l b false = (entry B u).F l b true
    rw [hf.reading _ match'.lastB,hf.reading _ match'.lastB,
      f.barrier_flat on' s'.symm hc he (by rw [← (mks u hu.1 le_rfl).1];omega)
        (fun z => by change _ ≤ (O'.s u.succ).start;have := late z;omega)]
  have tie (l r v) : (entry A u).tie l r = (entry B u).tie l v := by
    rw [tg _ match'.lastA,tf _ match'.lastB,ties];rfl
  exact (match'.neutral_step col h.linear hf.linear (h.paid_column_of_tags hf match' cols tags)
    flatB neutral hf.force_valid tie
    ha' (by omega)).trans (fixed _ (match'.liveB ha' (by omega)))

theorem changed_tables (front : ∀ d, Forward ix d) [Forward ix L.length] [Forward iy L.length] (lb : 191 ≤ n) (fixed : Incoming.ZeroTest B n)
    (first : FirstTurn N (Incoming.solve A n) i) : Incoming.PrefixMatch A B N := by
  have last : On N N := ⟨first.1.1.trans_le first.1.2,le_rfl⟩
  rcases w.last_cases ix iy front ex ey last with ⟨on,same,per⟩|⟨little,late⟩
  · exact w.all_tables ix iy h hf ex ey tg tf last on same per
  have eq := w.delayed ix iy h hf ex ey tg tf lb fixed last little late
  have bit := first.2.1
  rw [eq] at bit
  contradiction

end TailChart
end Burnside253.Paths.Hub
end

-- Burnside253/ViewFirst
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Any bar preceding the image of the first turn meets the old common
prefix, except possibly for a tail of fewer than 21 periods. -/
namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows Geometry Track
open Descending (State)
open Square (Bar Span)
variable {m n k N i d : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n} {p : ℕ → ℕ} {O : Config m} {x : State} {F W : Wd m} {I : Span}

private theorem turn_loss {A B : Wd m} {u : ℕ} {J J' : Span}
    (ed : Square.Side T D u A B J J') (sel : D.Rel = Selection.nextRel T k)
    (miss : ¬ReachesLeft B W F) (pre : A.take J.start = W.take J.start)
    (bar : Bar (nextRoots T hn) B d I) (lt : I.start < J'.start) :
    I.stop < max I.start F.length + 21*d := by
  have early := bar.order (ed.bars sel hn).2 lt
  obtain ⟨L,U,R,a,S,P,G,Q,ready,corr,rfl,rfl,rfl,st,st',wd,wd'⟩ := ed
  obtain ⟨y,z,l,c,e,_,change,run,hc,_,_⟩ := ready.left_change_plus sel corr
  obtain ⟨_,w,cw,rfl,read⟩ := bar
  change I.stop < J'.start + J'.width at early
  rw [st',wd'] at early
  rw [st'] at lt
  rw [st] at pre
  have cut := change.oldCut
  have small : l ≤ F.length := by
    by_contra! late
    have eq : (L++U++R).take l = (P++G++Q).take l := by
      apply List.ext_getElem?
      intro j
      by_cases hj : j < l
      · rw [List.getElem?_take_of_lt hj,List.getElem?_take_of_lt hj]
        exact change.same _ hj
      · rw [List.getElem?_eq_none (by rw [List.length_take];omega),
            List.getElem?_eq_none (by rw [List.length_take];omega)]
    have through : (L++U++R).take l = W.take l := by
      simpa only [List.take_take,Nat.min_eq_left cut] using congrArg (List.take l) pre
    apply miss
    refine ⟨(L++U++R).take l, by rw [eq]; exact List.take_prefix ..,
      by rw [through]; exact List.take_prefix ..,?_⟩
    rw [List.length_take,List.length_append,List.length_append]
    omega
  have order := read.order
  have hp := w.pos
  have ov := (read.ordered_overlap run cw change.newCurrent lt early).1
  have cut' := change.newCut
  by_cases done : I.stop ≤ l
  · omega
  have bnd := change.newSide.bound cw
    (read.restrict (a := max I.start l) (b := min I.stop c) (by omega) (by omega) (by omega))
    (by omega) (by omega)
  omega

/-- The estimate only uses the initial word up to the start of the first
turned bar. Thus a sufficiently long initial prefix can replace it. -/
theorem FirstTurn.loss (first : FirstTurn N x i) (g : Cube T D hn N p O)
    (miss : ¬ReachesLeft (g.v x).w W F)
    (initial : O.w.take (O.s i).start = W.take (O.s i).start)
    (bar : Bar (nextRoots T hn) (g.v x).w d I)
    (lt : I.start < ((g.v x).s i).start) :
    I.stop < max I.start F.length + 21*d := by
  obtain ⟨hi,bit,before⟩ := first
  let y := Function.update x i false
  have past : ∀ j ∈ active N y, i < j := by
    intro j hj
    obtain ⟨on,t⟩ := mem_active.mp hj
    rcases lt_trichotomy j i with lt|rfl|gt
    · rw [show y j = x j from Function.update_of_ne lt.ne _ _,before j on lt] at t
      contradiction
    · simp [y] at t
    · exact gt
  obtain ⟨st,_,pre⟩ := g.first32 hi y past
  have side := (g.pair hi x).side
  rw [← bit,Function.update_eq_self] at side
  apply turn_loss side g.rules.selected miss _ bar lt
  change (g.v y).w.take ((g.v y).s i).start = W.take ((g.v y).s i).start
  rw [st,← initial]
  simpa only [List.take_take,Nat.min_eq_left (Nat.le_add_right _ _)] using
    congrArg (List.take (O.s i).start) pre

theorem FirstTurn.covered21 (first : FirstTurn N x i) (g : Cube T D hn N p O)
    (miss : ¬ReachesLeft (g.v x).w O.w F)
    (bar : Bar (nextRoots T hn) (g.v x).w d I)
    (long : 21*d ≤ I.width) (after : F.length ≤ I.start) :
    ((g.v x).s i).start ≤ I.start := by
  by_contra! lt
  have bnd := first.loss g miss rfl bar lt
  unfold Span.stop at bnd
  omega

theorem FirstTurn.covered (first : FirstTurn N x i) (g : Cube T D hn N p O)
    (miss : ¬ReachesLeft (g.v x).w O.w F)
    (bar : Bar (nextRoots T hn) (g.v x).w d I)
    (long : 52*d ≤ I.width) (after : F.length < I.start) :
    ((g.v x).s i).start ≤ I.start :=
  first.covered21 g miss bar (by omega) after.le

/-- Version directly applicable to the missed prefix from TailChart.failure_iff. -/
theorem TailChart.covered {P L U V : Wd m} (t : TailChart T P L U V)
    (ix : Index (nextRoots T hn) N p O) (ex : O.w = T.can k P)
    (first : FirstTurn N x i) (g : Cube T D hn N p O)
    (miss : ¬ReachesLeft (g.v x).w L F)
    (bar : Bar (nextRoots T hn) (g.v x).w d I)
    (long : 21*d ≤ I.width) (after : F.length ≤ I.start) :
    ((g.v x).s i).start ≤ I.start := by
  have old : O.w.take (O.s i).start = L.take (O.s i).start := by
    have := (t.reach ix ex first.1).1
    rw [ex,t.target,List.take_append_of_le_length (by omega)]
  by_contra! lt
  have bnd := first.loss g miss old bar lt
  unfold Span.stop at bnd
  omega

end Burnside253.Paths.Hub
end

-- Burnside253/ViewReturn
section
-- SPDX-License-Identifier: GPL-3.0-only







/-! If all turned sites remain on the list then we can undo all
turns in the output cube. Every new site then has width below 52. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Square (Bar Span)
open Burnside253.Step (withRoots)
open Descending (Chain State entry live site flat)
variable {m n k N M i j t d b r : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {P Q L U V F G a : Wd m} {O Y : Config m} {p q : ℕ → ℕ} {A B C : Chain}
    {g : Cube T (withRoots T) hn N p O} {f : Cube T (withRoots T) hn M q Y}
    {x : State}

theorem Contact.returned [Stable T] (c : Contact g f x) (ix : Index (nextRoots T hn) N p O)
    (iy : Index (nextRoots T hn) M q Y) (hf : Records f C) (lb : 191 ≤ n)
    {a b : ℕ} (start : 0 < a) (bound : b ≤ M)
    (core : ∀ j, a < j → j < b → Essential (nextRoots T hn) Y.w (q j) (Y.s j))
    (all : ∀ i, On N i → x i = true → ∃ j, MatchSites N M (g.v x) Y i j) :
    Incoming.Returned C (MatchSites N M (g.v x) Y) a b := by
  classical
  let R := MatchSites N M (g.v x) Y
  let z : State := fun j => decide (∃ i, R i j ∧ x i = true)
  have crit j : z j = true ↔ ∃ i, R i j ∧ x i = true := decide_eq_true_iff
  have support (j : ℕ) (hj : z j = true) : ∃ i, R i j := by
    obtain ⟨i,v,_⟩ := (crit j).mp hj
    exact ⟨_,v⟩
  have bits : MatchBits N M (g.v x) Y x z := by
    refine ⟨?_,all,fun j _ => support j⟩
    intro i j e
    apply Bool.eq_iff_iff.mpr
    rw [crit]
    constructor
    · exact fun b => ⟨i,e,b⟩
    rintro ⟨t,r,b⟩
    rw [e.left_unique r (g.valid x).toOrdered,b]
  obtain ⟨word,same⟩ := c.after_iff bits
  have eq : renameBits x x = zero := by
    funext i
    unfold renameBits
    cases x i <;> rfl
  rw [eq,g.start] at word same
  intro j hj lo hi no
  have on := hf.isOn.mp hj
  constructor
  · have left : On M (j-1) := ⟨by omega,by omega⟩
    have right : On M (j+1) := ⟨by omega,by omega⟩
    obtain ⟨i,oi,bit,l,r,_⟩ := c.protected_triple iy Stable.mix ix (core _ lo hi)
      left on right (by omega) (by omega) ⟨on,fun i h => no i h⟩
    obtain ⟨t,m⟩ := all _ oi bit
    rw [m.2.2] at l r
    have := (iy.le_start left m.2.1).mpr l
    exact ⟨_,_,m,(iy.le_start m.2.1 right).mpr r,by omega⟩
  intro thick
  have bit : z j = false := by
    by_contra! b
    obtain ⟨i,v⟩ := support _ (Bool.eq_true_of_not_eq_false b)
    exact no _ v
  have missing : ¬f.mark z j 45 := by
    intro rich45
    apply thick.1
    intro l r
    rw [hf.reading _ hj,hf.period _ hj]
    have short := f.dropped_row Stable.mix on g ix word.symm
      (fun i hi e => no i ((same _ _).mpr ⟨hi,on,e⟩)) rich45
      (Cube.patch j l false r) (by simp [Cube.patch,bit])
    exact_mod_cast short.le
  have small : f.w z j < 46*q j :=
    lt_of_not_ge (fun w => missing (Marked.of_long ((f.valid z).bar _ on) w))
  have sm : Incoming.readAt C z j ≤ 46*(entry C j).p := by
    rw [hf.read_at on,hf.period _ hj]
    exact_mod_cast small.le
  rw [Incoming.readAt,bit] at sm
  apply thick.2 _ _ sm
  have low := hf.untagged on (x:=z) missing
  rw [bit] at low
  exact fun a r => hf.paid_low hf.force_valid hj lb (low a r)

theorem Contact.hit (c : Contact g f x) (iy : Index (nextRoots T hn) M q Y)
    (hi : On N i) (long : 52*p i ≤ ((g.v x).s i).width) :
    ∃ j, MatchSites N M (g.v x) Y i j := by
  have bar := (g.valid x).bar i hi
  rw [c.word] at bar
  obtain ⟨j,hj,s,_⟩ := Pin.locate iy f.pin_start bar long
  exact ⟨_,hi,hj,congrArg Span.start s⟩

end Burnside253.Paths.Track
end

-- Burnside253/ViewLeft
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! The first changed mark at a failed prefix test begins before
two copies and ends before four copies of the unresolved period. -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Track
open Descending (State)
open Square (Bar Span)
variable {m n k N i d : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n} {p : ℕ → ℕ} {O : Config m} {x : State}
    {P L U V F G a b X Z : Wd m} {I : Span}

/-- The two-period obstruction for any current bar, including an
image too short to belong to the complete 52-period index. -/
theorem Square.Bar.stop_in_power {h z : ℕ} (bar : Bar (nextRoots T hn) X d I)
    (ha : Hub.NewFree T a) (old : Z ∈ T.Can k) (sub : ten a <:+: Z)
    (ex : X = F++(List.replicate h a).flatten++G)
    (start : I.start ≤ F.length+z) (room : z+2*a.length ≤ h*a.length) :
    I.stop < F.length+z+2*a.length := by
  by_contra! bad
  obtain ⟨_,line,⟨b,hb,r,eq⟩,_,rd⟩ := bar
  let A := (List.replicate h a).flatten
  let W := (A.drop z).take (2*a.length)
  have len : W.length = 2*a.length := by
    unfold W A
    rw [List.length_take,List.length_drop,length_flatten_replicate]
    omega
  have fa : FracPower a W :=
    ⟨h,(List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix⟩
  have fb : FracPower b W := by
    apply fracPower_of_letters ((nextRoots T hn).primitive _ hb).length_pos (ρ:=r+(F.length+z))
    intro t ht
    rw [len] at ht
    have bound : z+t < A.length := by unfold A;rw [length_flatten_replicate];omega
    unfold W
    rw [List.getElem?_take_of_lt ht,List.getElem?_drop,←at_middle F A G bound]
    rw [ex,eq] at rd
    unfold A
    rw [rd.at_pos _ (by omega) (by omega),lineOf_pw]
    simp only [Nat.add_assoc]
  rw [nextRoots_eq T (Burnside253.Step.withRoots T) hn rfl] at hb
  exact (Hub.splice_overlap hn rfl ha.1 ha.2.2 old sub hb fa fb).ne len

namespace Hub.TailChart
variable (t : TailChart T P L U V) (ix : Index (nextRoots T hn) N p O)
    (ex : O.w = T.can k P) (first : FirstTurn N x i) (g : Cube T D hn N p O)
include t ix ex first

/-- No tenth power of a selected root starting after the missed cut
can finish on the new free side of the first turn. -/
theorem first_ten {H R : Wd m} (w : (g.v x).w = H++ten b++R)
    (miss : ¬ReachesLeft (g.v x).w L F) (after : F.length ≤ H.length)
    (hb : Selection.Root T k b) :
    ((g.v x).s i).start < (H++ten b).length := by
  have top := (t.reach ix ex first.1).1
  obtain ⟨hi,bit,before⟩ := first
  let y := Function.update x i false
  have past : ∀ j ∈ active N y, i < j := by
    intro j hj
    obtain ⟨on,t⟩ := mem_active.mp hj
    rcases lt_trichotomy j i with lt|rfl|gt
    · rw [show y j = x j from Function.update_of_ne lt.ne _ _,before j on lt] at t
      contradiction
    · simp [y] at t
    · exact gt
  obtain ⟨st,_,pre⟩ := g.first32 hi y past
  have side := (g.pair hi x).side
  rw [← bit,Function.update_eq_self] at side
  change Square.Side T D (p i) (g.v y).w (g.v x).w ((g.v y).s i) ((g.v x).s i) at side
  obtain ⟨A,X,B,c,S,W,Y,Q,ready,corr,_,old,out,st₁,st₂,_⟩ := side
  obtain ⟨_,_,l,e,_,_,ch,_,le,_⟩ := ready.left_change_plus g.rules.selected corr
  have cut := ch.oldCut
  have small : l ≤ F.length := by
    by_contra! lost
    have len : l ≤ (O.s i).start + 25*p i := by omega
    rw [old] at pre
    have safe : (A++X++B).take l = L.take l := by
      have eq := congrArg (List.take l) pre
      rw [List.take_take,List.take_take,Nat.min_eq_left len,ex,t.target,
        List.take_append_of_le_length (show l ≤ L.length by omega)] at eq
      exact eq
    have same : (A++X++B).take l = (g.v x).w.take l := by
      rw [out]
      apply List.ext_getElem?
      intro j
      by_cases hj : j < l
      · rw [List.getElem?_take_of_lt hj,List.getElem?_take_of_lt hj]
        exact ch.same _ hj
      · rw [List.getElem?_eq_none (by rw [List.length_take];omega),
            List.getElem?_eq_none (by rw [List.length_take];omega)]
    apply miss
    refine ⟨L.take l,by rw [←safe,same];exact List.take_prefix ..,List.take_prefix ..,?_⟩
    rw [List.length_take]
    omega
  by_contra! late
  rw [List.length_append,ten,length_flatten_replicate] at late
  obtain ⟨u,read⟩ := (frac_iff hb.prim H (ten b) R).mp ⟨10,List.infix_refl _⟩
  have cur : (nextRoots T hn).family.current (lineOf b hb.prim u) := ⟨b,hb,u,rfl⟩
  apply ch.newSide _ cur H.length H.length (by omega) (by change H.length+10*b.length ≤ e;omega)
  intro j hj
  change j < 10*b.length at hj
  rw [←out,w]
  exact read.at_pos _ (by omega) (by rw [ten,length_flatten_replicate];omega)

theorem first_start (w : (g.v x).w = F++ten a++G)
    (miss : ¬ReachesLeft (g.v x).w L F) (ha : NewFree T a) :
    ((g.v x).s i).start < F.length+2*a.length := by
  obtain ⟨b,hb,cy,_⟩ := ha.hidden_root hn (g.valid x).can ⟨F,G,w.symm⟩
  obtain ⟨A,B,C,e,pre,len,_⟩ := double_cyclic ha.1.length_pos cy
  have word : (g.v x).w = (F++A)++ten b++(B++ten b++C++(List.replicate 7 a).flatten++G) := by
    rw [w,ten,show 10 = 3+7 by decide,flatten_replicate_add,e]
    simp only [List.append_assoc]
  have short := t.first_ten ix ex first g word miss (by rw [List.length_append];omega) hb
  rw [List.length_append,List.length_append] at short
  rw [List.length_append] at len
  omega

theorem first_stop (w : (g.v x).w = F++ten a++G)
    (miss : ¬ReachesLeft (g.v x).w L F) (ha : NewFree T a) :
    ((g.v x).s i).stop < F.length+4*a.length := by
  have st := t.first_start ix ex first g w miss ha
  have b := (g.valid x).bar _ first.1
  have cap := b.stop_in_power (h:=10) (z:=2*a.length) ha (g.valid x).can ⟨F,G,w.symm⟩
    w st.le (by omega)
  omega

end Hub.TailChart
end Burnside253.Paths
end

-- Burnside253/ViewBlock
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Comparison along a common list ending at N. Before its end all
images on the path survive. If the last image is also long, there
cannot be eight translates after the image of the first turn. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Square (Bar Span)
open Burnside253.Step (withRoots)
open Descending (Chain State entry live site flat)
variable {m n k N M i j t d b r : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {P Q L U V F G a : Wd m} {O Y : Config m} {p q : ℕ → ℕ} {A B C : Chain}
    {g : Cube T (withRoots T) hn N p O} {f : Cube T (withRoots T) hn M q Y}
    {x : State}


theorem Records.head (h : Records g A) (first : FirstTurn N (Incoming.solve A n) i) :
    Incoming.HeadChange A n i := by
  refine ⟨first.2.1,.inr ?_⟩
  by_cases b : live A (i-1)
  · exact first.2.2 _ (h.isOn.mp b) (by have := first.1.1;omega)
  exact Incoming.outside b _

theorem Cube.first_long (g : Cube T (withRoots T) hn N p O)
    (first : FirstTurn N x N) : 51*p N ≤ ((g.v x).s N).width := by
  have v := (g.valid x).turned N first.1 (mem_active.mpr ⟨first.1,first.2.1⟩)
  have no : N-1 ∉ active N x := by
    intro e
    obtain ⟨on,bit⟩ := mem_active.mp e
    rw [first.2.2 _ on (by have := first.1.1;omega)] at bit
    contradiction
  have nxt : N+1 ∉ active N x := by simp [On]
  simpa only [debt,ite_eq_right no,ite_eq_right nxt,Nat.add_zero] using v

theorem Records.seen_rich (h : Records g A) (v : Incoming.Valid B n)
    (fixed : Incoming.ZeroTest B n) (u : Incoming.PrefixMatch A B N)
    (lb : 191 ≤ n) (pos : 0 < j) (hi : j < N) (seen : Incoming.Seen A B n j) :
    Square.Rich (nextRoots T hn) (g.v (Incoming.solve A n)).w (p j) ((g.v (Incoming.solve A n)).s j) := by
  have on : On N j := ⟨pos,hi.le⟩
  let z := Incoming.solve A (n:ℤ)
  by_contra missing
  have low := h.untagged on (x:=z) (fun r => missing (rich_iff_mark.mpr r))
  have small : g.w z j < 46*p j :=
    lt_of_not_ge (fun w => missing (rich_iff_mark.mpr (Marked.of_long ((g.valid z).bar _ on) w)))
  have a : Sweep.len A z j ≤ 46*(entry A j).p := by
    rw [h.period _ (h.isOn.mpr on),h.length_at (h.isOn.mpr on)]
    exact_mod_cast small.le
  exact u.seen_bound h.force_valid v fixed (by exact_mod_cast lb) pos hi seen (z (j-1)) (z (j+1)) a
    (fun l r => h.paid_low h.force_valid (h.isOn.mpr on) lb (low l r))

namespace Contact
variable (c : Contact g f (Incoming.solve A n))
    (ix : Index (nextRoots T hn) N p O) (iy : Index (nextRoots T hn) M q Y)
    (h : Records g A) (hf : Records f C)
    (v : Incoming.Valid B n) (fixed : Incoming.ZeroTest B n)
    (u : Incoming.PrefixMatch A B N) (first : FirstTurn N (Incoming.solve A n) i)
    (lb : 191 ≤ n)

include c iy h v fixed u first lb

theorem visible [Stable T] (lo : i ≤ j) (hi : j < N) :
    ∃ t, MatchSites N M (g.v (Incoming.solve A n)) Y j t := by
  have pos := first.1.1.trans_le lo
  have on : On N j := ⟨pos,hi.le⟩
  have seen := u.seen_all fixed first.1.1 (h.head first) lo hi
  by_contra! miss
  have rich45 := h.seen_rich v fixed u lb pos hi seen
  apply u.seen72 h.force_valid v fixed (by exact_mod_cast lb) pos hi seen
  intro l r
  rw [h.reading _ (h.isOn.mpr on),h.period _ (h.isOn.mpr on)]
  have short := g.dropped_row Stable.mix on f iy c.word
    (fun t ht e => miss t ⟨on,ht,e.symm⟩) (rich_iff_mark.mp rich45)
    (Cube.patch j l (Incoming.solve A n j) r) (by simp [Cube.patch])
  exact_mod_cast short.le

theorem start_match [Stable T] : ∃ t, MatchSites N M (g.v (Incoming.solve A n)) Y i t := by
  rcases first.1.2.eq_or_lt with rfl|lt
  · exact c.hit_rich iy first.1 (g.carried_of_long first.1 (g.first_long first))
  exact c.visible iy h v fixed u first lb le_rfl lt

include hf

theorem eight_last [Stable T] (early : ((g.v (Incoming.solve A n)).s i).start ≤ (Y.s t).start)
    (liveT : On M t) (per : Incoming.Repeated C t (t+7*r) r) :
    ∀ a j, MatchSites N M (g.v (Incoming.solve A n)) Y a j → t+4*r ≤ j → a = N := by
  have hr := per.pos
  have small : Incoming.Repeated C t (t+4*r) r :=
    ⟨per.start,hr,fun _ l _ => per.per _ l (by omega),fun _ l _ => per.eq _ l (by omega)⟩
  obtain ⟨d,e⟩ := c.start_match iy h v fixed u first lb
  have le := (iy.le_start e.2.1 liveT).mpr (e.2.2.symm.le.trans early)
  have full := fun j => c.visible (j:=j) iy h v fixed u first lb
  have p := c.paired h hf
  intro a j f high
  rcases f.1.2.eq_or_lt with eq|lt
  · exact eq
  obtain ⟨k,l,_,s⟩ := u.block fixed (h.head first) first.1.1 p c.order full e f lt le (by omega)
  exact ((u.block_limit fixed (h.head first) first.1.1 p c.order full h.force_valid (c.paidBlock h hf)
    l s f lt small).not_ge high).elim

include ix

theorem eight_missing [Stable T]
    (core : ∀ j, t < j → j < t+7*r → Essential (nextRoots T hn) Y.w (q j) (Y.s j))
    (early : ((g.v (Incoming.solve A n)).s i).start ≤ (Y.s t).start)
    (liveT : On M t) (endOn : On M (t+7*r)) (per : Incoming.Repeated C t (t+7*r) r) :
    Incoming.solve A n N = true ∧
      ∀ j, ¬MatchSites N M (g.v (Incoming.solve A n)) Y N j := by
  have aux (all : Incoming.solve A n N = true →
      ∃ j, MatchSites N M (g.v (Incoming.solve A n)) Y N j) : False := by
    have every (a) (ha : On N a) (yes : Incoming.solve A n a = true) :
        ∃ j, MatchSites N M (g.v (Incoming.solve A n)) Y a j := by
      rcases ha.2.eq_or_lt with eq|lt
      · subst a; exact all yes
      have lower := le_of_not_gt fun e => by rw [first.2.2 a ha e] at yes;contradiction
      exact c.visible iy h v fixed u first lb lower lt
    obtain ⟨d,e⟩ := c.start_match iy h v fixed u first lb
    have le := (iy.le_start e.2.1 liveT).mpr (e.2.2.symm.le.trans early)
    exact u.no_eight fixed (h.head first) first.1.1 (c.paired h hf) c.order
      (fun j => c.visible (j:=j) iy h v fixed u first lb)
      h.force_valid v (by exact_mod_cast lb) (c.paidBlock h hf) e le (fun _ _ s => s.1.2)
      (c.returned ix iy hf lb liveT.1 endOn.2 core every) (hf.isOn.mpr endOn) per
  exact ⟨by by_contra bad; exact aux fun h => (bad h).elim,fun j e => aux fun _ => ⟨j,e⟩⟩

end Contact
end Burnside253.Paths.Track
end

-- Burnside253/ViewInner
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! No long site lies strictly inside a missed tenth power in the
normal form of a prefix. Only the previous rank is assumed here. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Square (Bar Span)
open Burnside253.Step (withRoots)
open Descending (Chain State entry live site flat)
variable {m n k N M i j t d b r : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {P Q L U V F G a : Wd m} {O Y : Config m} {p q : ℕ → ℕ} {A B C : Chain}
    {g : Cube T (withRoots T) hn N p O} {f : Cube T (withRoots T) hn M q Y}
    {x : State}

theorem Contact.no_eight [Stable T] (c : Contact g f (Incoming.solve A n))
    (ix : Index (nextRoots T hn) N p O) (iy : Index (nextRoots T hn) M q Y)
    (h : Records g A) (hf : Records f C)
    (v : Incoming.Valid B n) (fixed : Incoming.ZeroTest B n)
    (u : Incoming.PrefixMatch A B N) (first : FirstTurn N (Incoming.solve A n) i)
    (lb : 191 ≤ n) (early : ((g.v (Incoming.solve A n)).s i).start ≤ (Y.s t).start)
    (core : ∀ j, t < j → j < t+7*r → Essential (nextRoots T hn) Y.w (q j) (Y.s j))
    (liveT : On M t) (endOn : On M (t+7*r)) (per : Incoming.Repeated C t (t+7*r) r) :
    False := by
  obtain ⟨bit,absent⟩ := c.eight_missing ix iy h hf v fixed u first lb core early liveT endOn per
  have goal := c.eight_last iy h hf v fixed u first lb early liveT per
  have hi : On N N := ⟨first.1.1.trans_le first.1.2,le_rfl⟩
  have hr := per.pos
  have cap := endOn.2
  have missed (j : ℕ) (lo : t+4*r ≤ j) (a : ℕ) : ¬MatchSites N M (g.v (Incoming.solve A n)) Y a j := by
    intro e
    have eq := goal a j e lo
    subst a
    exact absent j e
  have unique (a j : ℕ) (pay : a ∈ g.fee (Incoming.solve A n) M Y j) : a = N := by
    obtain ⟨⟨on,b⟩,no⟩ := Cube.mem_unseen.mp (Finset.mem_filter.mp pay).1
    rcases on.2.eq_or_lt with eq|lt
    · exact eq
    have low := le_of_not_gt fun e => by rw [first.2.2 a on e] at b; contradiction
    obtain ⟨u,match'⟩ := c.visible iy h v fixed u first lb low lt
    exact (no u match').elim
  have paid (j : ℕ) (lo : t+4*r < j) (up : j < t+7*r) :
      N ∈ g.fee (Incoming.solve A n) M Y j := by
    by_cases hit : ∃ a, a ∈ g.fee (Incoming.solve A n) M Y j
    · obtain ⟨a,ha⟩ := hit
      rwa [unique _ _ ha] at ha
    have free := Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr (not_exists.mp hit))
    have on : On M j := ⟨by omega,by omega⟩
    obtain ⟨b,gap⟩ := (g.valid (Incoming.solve A n)).toOrdered.gap (M:=Y.s j)
      (fun a ha eq => missed j lo.le a ⟨ha,on,eq⟩)
    have site : InCut N M (g.v (Incoming.solve A n)) Y b j := ⟨on,gap⟩
    obtain ⟨l,r,yes,left,right,_⟩ := c.free_turn iy Stable.mix ix site
      (core _ (by omega) up) ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ free
    rcases yes with yes|yes
    · obtain ⟨a,m,_⟩ := left.mp yes
      exact (missed (j-1) (by omega) a m).elim
    obtain ⟨a,m,_⟩ := right.mp yes
    exact (missed (j+1) (by omega) a m).elim
  have eq := c.fee_unique iy (paid (t+4*r+1) (by omega) (by omega))
    (paid (t+4*r+2) (by omega) (by omega))
  omega

end Burnside253.Paths.Track

namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Track
open Square (Bar Span)
open Burnside253.Step (withRoots)
open Descending (Chain State entry live site flat)
variable {m n k N M i j t d b r : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {P Q L U V F G a : Wd m} {O O' Y : Config m} {p q v : ℕ → ℕ} {A B C : Chain}
    {g : Cube T (withRoots T) hn N p O} {f : Cube T (withRoots T) hn M q O'}

namespace TailChart
variable (w : TailChart T P L U V) (ix : Index (nextRoots T hn) N p O)
   (iy : Index (nextRoots T hn) M q O') (h : Records g A) (hf : Records f B)
   (ex : O.w = T.can k P) (ey : O'.w = P++Q)
   (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
   (tf : ∀ j, live B j → (entry B j).tie = f.priority listCode j)

variable {D : ℕ} {I : Span}
include w ix h ex tg

theorem no_inner (front : ∀ d, Forward ix d) [Burnside253.Paths.Hub.Stable T] (lb : 191 ≤ n) (mem : P++Q ∈ Decided.fixedWords T)
    (first : FirstTurn N (Incoming.solve A n) i)
    (ha : NewFree T a) (eq : (g.v (Incoming.solve A n)).w = F++ten a++G)
    (miss : ¬ReachesLeft (g.v (Incoming.solve A n)).w L F)
    (bar : Bar (nextRoots T hn) (g.v (Incoming.solve A n)).w D I)
    (large : Square.Rich (nextRoots T hn) (g.v (Incoming.solve A n)).w D I) (left : F.length < I.start)
    (right : I.stop < F.length+10*a.length) : False := by
  obtain ⟨_,_,_,B,_,iy,ey,hf,tf,dest,fixed⟩ := front_fixed hn mem
  letI := front L.length
  letI := dest L.length
  have u := w.changed_tables ix iy h hf ex ey tg tf front lb fixed first
  have out := h.solve_strip ix (by omega)
  have fl := Flexible.of_strip (by omega : 144 ≤ n)
    (widen out (show 44 ≤ n-144 by omega))
  obtain ⟨M,v,Y,C,l,il,ec,hl,tl,atlas⟩ := Orbit.chart (by omega) fl ha eq
  have ct : Contact g l (Incoming.solve A n) := ⟨ec.symm⟩
  rw [← ec] at large
  obtain ⟨t,z,r,ss,core⟩ := atlas.shift large ⟨left,right⟩
  have old := out.1
  rw [← ec] at old
  have word := ec.trans eq
  have size := ss.eight il ha old word
  have block := ss.block word hl tl
  have per : Incoming.Repeated C t (t+7*r) r :=
    ⟨block.start,block.pos,fun _ a b => block.per _ a (by omega),fun _ a b => block.eq _ a (by omega)⟩
  have ht := ss.first.1
  have y := l.pin_start.bar _ ht
  rw [ec] at y
  have early := w.covered ix ex first g miss y (by
    have := il.width_lower ht
    omega) ss.first.2.1.le
  exact ct.no_eight ix il h hl hf.force_valid fixed u first lb early
    (fun j a b => core j a (by omega)) ht (ss.range _ ⟨by omega,size⟩).1 per

end TailChart
#print axioms TailChart.no_inner
end Burnside253.Paths.Hub
end

-- Burnside253/ViewSound
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! A silent edge at the right of a common table blocks the first
change, including at the penultimate position. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Square (Bar Span)
open Burnside253.Step (withRoots)
open Descending (Chain State entry live site flat)
variable {m n k N M i j t d b r : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {P Q L U V F G a : Wd m} {O Y : Config m} {p q : ℕ → ℕ} {A B C : Chain}
    {g : Cube T (withRoots T) hn N p O} {f : Cube T (withRoots T) hn M q Y}
    {x : State}

theorem Records.bound31 [st : Stable T] (h : Records g A) (on : On N i) :
    g.w (Incoming.solve A n) i + 31*p i ≤ n*p i + 2 := by
  have live := h.isOn.mpr on
  have eq := Sweep.output_width h.force_valid.toGood i live
  unfold Sweep.bound at eq
  simp only [h.length_at live,Descending.site,h.period _ live,↓reduceIte] at eq
  have lt := Nat.mul_le_mul_right (p i) st.lb
  unfold Cube.w
  rw [add_mul] at eq
  omega

theorem Contact.next_visible [Stable T] (c : Contact g f (Incoming.solve A n))
    (iy : Index (nextRoots T hn) M q Y) (dest : ∀ d, Forward iy d) (h : Records g A)
    (hj : On N j) (hk : On N (j+1)) (sound : ¬ Descending.silent A j true)
    (gap : ((g.v (Incoming.solve A n)).s j).stop ≤ ((g.v (Incoming.solve A n)).s (j+1)).start)
    (rich45 : Square.Rich (nextRoots T hn) (g.v (Incoming.solve A n)).w
      (p (j+1)) ((g.v (Incoming.solve A n)).s (j+1))) :
    ∃ t, MatchSites N M (g.v (Incoming.solve A n)) Y (j+1) t := by
  let x := Incoming.solve A (n:ℤ)
  have low : LightL (nextRoots T hn) (g.v x).w (p (j+1)) ((g.v x).s (j+1)) := by
    right
    intro r I bar ri lt
    have pre := (g.valid x).bar _ hj
    have pos := ((g.valid x).bar _ hk).pos
    by_cases between : ((g.v x).s j).start < I.start
    · have wide : WideGap (nextRoots T hn) (g.v x).w ((g.v x).s j) ((g.v x).s (j+1)) :=
        ⟨_,_,bar,between,lt,.inl ri.width⟩
      exact (sound (h.quiet_hidden Stable.mix hj hk (fun _ => h.bound31 hj)
        (fun _ => h.bound31 hk) wide).1).elim
    have limit : I.stop ≤ ((g.v x).s j).stop := by
      rcases (le_of_not_gt between).eq_or_lt with eq|lt
      · rw [(bar.inject pre eq).1]
      exact (bar.order pre lt).le
    have e : I.stop ≤ ((g.v x).s (j+1)).start := limit.trans gap
    unfold Span.contact
    omega
  rw [c.word] at low rich45
  obtain ⟨t,on,e,_⟩ := (dest (((g.v x).s (j+1)).stop+1)).covers _ _ rich45
    (Nat.lt_succ_self _) low
  exact ⟨t,hk,on,congrArg Span.start e.symm⟩

theorem Records.sound (h : Records g A)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (v : Incoming.Valid B n) (fixed : Incoming.ZeroTest B n)
    (u : Incoming.PrefixMatch A B N) (first : FirstTurn N (Incoming.solve A n) i)
    (lo : i ≤ j) (hi : j < N) : ¬ Descending.silent A j true := by
  intro silent
  have lj := first.1.1.trans_le lo
  have hj := u.liveA lj hi.le
  have pref : Incoming.PrefixMatch A B j :=
    ⟨hj,u.liveB lj hi.le,fun _ l _ => u.per _ l (by omega),fun _ l _ => u.eq _ l (by omega)⟩
  have quiet := (silent.resolve_left
    (not_not.mpr (u.liveA (Nat.succ_pos j) hi))).1
  have tie (l r s) : (entry A j).tie l r = (entry B j).tie l s := by
    rw [← u.read hi,tg _ hj]; rfl
  have off (t) (p : 0 < t) (t₁ : t ≤ j) : Incoming.step A n zero t = false :=
    (pref.flat_step h.force_valid v (by rw [u.read hi]) (by rw [u.paidAt hi]) quiet
      (fun l r s _ _ _ => tie l r s) p t₁).trans (fixed t (pref.liveB p t₁))
  have eq := Incoming.segment_zero hj off (.inl silent) first.1.1 lo
  exact Bool.noConfusion (eq.symm.trans first.2.1)

theorem Contact.sound (c : Contact g f x)
    (h : Records g A) (hf : Records f C)
    (m₁ : MatchSites N M (g.v x) Y j t) (m₂ : MatchSites N M (g.v x) Y (j+1) b)
    (active : ¬Descending.silent A j true) :
    b = t+1 ∧ ¬Descending.silent C t true := by
  have p := c.paired h hf
  have on := (p.places _ _ m₁).1
  have alive : ¬Descending.silent (Incoming.relabel A x) j true :=
    mt (((Incoming.relabel_mirror A x).silent_iff on true).mp) active
  have hit : MatchSites N M (g.v x) Y (j+1) (t+1) := by
    by_contra no
    exact alive (p.silent_gap (d:=true) c.order m₁ m₂ no)
  have eq := m₂.right_unique hit f.pin_start
  have prev : MatchSites N M (g.v x) Y (Descending.next (j+1) false)
      (Descending.next (t+1) false) := by simp [Descending.next,m₁]
  refine ⟨eq,?_⟩
  intro sil
  have a₁ := (p.places _ _ hit).2
  obtain ⟨l,r⟩ := sil.resolve_left (not_not.mpr a₁)
  exact alive (.inr ⟨(p.flat_iff (d:=true) m₁ hit).mpr l,
    (p.flat_iff (d:=false) hit prev).mpr r⟩)

theorem Contact.no_doors {l r : Wd m} (c : Contact g f x)
    (h : Records g A) (hf : Records f C)
    (m₁ : MatchSites N M (g.v x) Y j t) (m₂ : MatchSites N M (g.v x) Y (j+1) b)
    (active : ¬Descending.silent A j true)
    (eq : (g.v x).w = P++ten l++U++ten r++Q)
    (hl : Selection.Root T k l) (hr : Selection.Root T k r)
    (left : ((g.v x).s j).stop ≤ P.length)
    (right : (P++ten l++U++ten r).length ≤ ((g.v x).s (j+1)).start) : False := by
  obtain ⟨rfl,no⟩ := c.sound h hf m₁ m₂ active
  rw [m₁.span (g.valid _).toOrdered f.pin_start c.word] at left
  rw [m₂.2.2] at right
  exact no (hf.silent_pair m₁.2.1 m₂.2.1 (c.word.symm.trans eq) hl hr left right).1

end Burnside253.Paths.Track
end

-- Burnside253/ViewShort
section
-- SPDX-License-Identifier: GPL-3.0-only





/-! A short final image cannot sit after the first full period
of the missed power. A translated copy would protect it. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Square (Bar Span)
open Burnside253.Step (withRoots)
open Descending (Chain State entry live site flat)
variable {m n k N M i j t d b r : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {P Q L U V F G a : Wd m} {O Y : Config m} {p q : ℕ → ℕ} {A B C : Chain}
    {g : Cube T (withRoots T) hn N p O} {f : Cube T (withRoots T) hn M q Y}
    {x : State}

theorem Cube.short_end_le (g : Cube T (withRoots T) hn N p O)
    (ix : Index (nextRoots T hn) N p O) (hj : On N j) (last : On N N) (near : j+1=N)
    (eq : (g.v x).w = F++ten a++G) (pos : 0 < a.length)
    (prev : ((g.v x).s j).start ≤ F.length)
    (short : ¬Square.Rich (nextRoots T hn) (g.v x).w (p N) ((g.v x).s N))
    (endp : ((g.v x).s N).stop < F.length+10*a.length) :
    ((g.v x).s N).start ≤ F.length+a.length := by
  by_contra! late
  have target := (g.valid x).bar _ last
  obtain ⟨J,bar,st,width⟩ := target.previous eq late endp
  have previous_mark : Marked (nextRoots T hn) (g.v x).w (p N) J 25 := by
    obtain ⟨u,cu,pu,ru,a₀,lo,hi,cl⟩ := (g.valid x).beside_mark last (i:=N+1)
      (fun h => by have := (mem_active.mp h).1.2;omega) (.inl rfl)
    obtain ⟨_,v,cv,pv,rv⟩ := bar
    let b := a₀-a.length
    have ab : b+a.length=a₀ := by unfold b;omega
    have e : J.stop+a.length = ((g.v x).s N).stop := by unfold Span.stop;omega
    refine ⟨v,cv,pv,rv,b,by omega,by omega,?_⟩
    apply (Line.clean_transfer (pu.trans pv.symm) (s:=a₀) (t:=b) ?_).mp cl
    apply Line.phase (pu.trans pv.symm)
    intro h hh
    have w := block_letter (q:=10) (z:=b+h-F.length) eq (by omega)
    rw [show F.length+(b+h-F.length)=b+h by omega,
        show F.length+(b+h-F.length+a.length)=a₀+h by omega,
        ru.at_pos (a₀+h) (by omega) (by omega),rv.at_pos (b+h) (by omega) (by omega)] at w
    exact (Option.some.inj w).symm
  have full (y : State) (off : j ∉ active N y) :
      Square.Rich (nextRoots T hn) (g.v y).w (p N) ((g.v y).s N) :=
    g.rich_unmoved ix last (by rwa [show N-1=j by omega])
      (fun h => by have := (mem_active.mp h).1.2;omega)
  apply short
  by_cases hit : j ∈ active N x
  · have lo := (g.valid x).beside last (i:=N+1)
      (fun h => by have := (mem_active.mp h).1.2;omega) (.inl rfl)
    have ed := g.pair hj x
    rw [← (mem_active.mp hit).2,Function.update_eq_self] at ed
    have lt := (GapShield.reflect_lt bar target).mpr (by omega)
    have gt := (GapShield.reflect_lt ((g.valid x).bar _ hj) bar).mpr (by omega)
    obtain ⟨back,_⟩ := GapShield.protected_screen g.rules.selected
      (ed.side.mirror g.rules.selected) (bar.mirror g.rules.selected)
      (target.mirror g.rules.selected) lt gt
      (.inr ⟨previous_mark.mirror (by decide) (bar.mirror g.rules.selected),
        .inr (by
          have := (target.mirror g.rules.selected).smaller_contact (bar.mirror g.rules.selected) lt
          omega)⟩)
    have same := (((g.valid (Function.update x j false)).bar _ last).mirror g.rules.selected).inject
      back (ed.right _ last (by omega)).same
    have val := congrArg Span.width same.1
    simp only [Span.width_reflect] at val
    exact Back.rich_same (ed.right _ last (by omega)) (full _ (by simp)) target val
  · exact full x hit

end Burnside253.Paths.Track
end

-- Burnside253/ViewEnds
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! The images after the first turn are confined to the left of a
missed tenth power. An exception at the final site costs one period. -/
namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Track
open Square (Bar Span)
open Burnside253.Step (withRoots)
open Descending (Chain State entry live site flat)
variable {m n k N M i j t d b r : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {P Q L U V F G a : Wd m} {O O' Y : Config m} {p q v : ℕ → ℕ} {A B C : Chain}
    {g : Cube T (withRoots T) hn N p O} {f : Cube T (withRoots T) hn M q O'}

namespace TailChart
variable (w : TailChart T P L U V) (ix : Index (nextRoots T hn) N p O)
   (iy : Index (nextRoots T hn) M q O') (h : Records g A) (hf : Records f B)
   (ex : O.w = T.can k P) (ey : O'.w = P++Q)
   (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
   (tf : ∀ j, live B j → (entry B j).tie = f.priority listCode j)

include w ix h ex tg

theorem end_bound (front : ∀ d, Forward ix d) [Burnside253.Paths.Hub.Stable T] (lb : 191 ≤ n) (mem : P++Q ∈ Decided.fixedWords T)
    (first : FirstTurn N (Incoming.solve A n) i)
    (ha : NewFree T a) (eq : (g.v (Incoming.solve A n)).w = F++ten a++G)
    (miss : ¬ReachesLeft (g.v (Incoming.solve A n)).w L F) :
    ((g.v (Incoming.solve A n)).s N).stop < F.length+3*a.length := by
  obtain ⟨_,_,_,B,_,iy,ey,hf,tf,dest,fixed⟩ := front_fixed hn mem
  letI := front L.length
  letI := dest L.length
  have u := w.changed_tables ix iy h hf ex ey tg tf front lb fixed first
  have out := h.solve_strip ix (by omega)
  have fl := Flexible.of_strip (by omega : 144 ≤ n)
    (widen out (show 44 ≤ n-144 by omega))
  obtain ⟨_,_,_,C,l,il,ec,hl,tl,forward⟩ := flex_front (by omega) fl
  have ct : Contact g l (Incoming.solve A n) := ⟨ec.symm⟩
  let x := Incoming.solve A n
  have old := (g.valid x).can
  have sub : ten a <:+: (g.v x).w := ⟨F,G,eq.symm⟩
  have fi := first.1.1
  have li := first.1.2
  have last : On N N := ⟨by omega,le_rfl⟩
  have long (j : ℕ) (lo : i ≤ j) (hi : j < N) : Square.Rich (nextRoots T hn) (g.v x).w (p j) ((g.v x).s j) := by
    have on : On N j := ⟨by omega,hi.le⟩
    have seen := u.seen_all fixed fi (h.head first) lo hi
    exact h.seen_rich hf.force_valid fixed u lb on.1 hi seen
  have base : ((g.v x).s i).start ≤ F.length := by
    by_contra! late
    have len : Square.Rich (nextRoots T hn) (g.v x).w (p i) ((g.v x).s i) := by
      rcases li.eq_or_lt with rfl|lt
      · exact rich_iff_mark.mpr (Marked.of_long ((g.valid x).bar _ first.1) (by have := g.first_long first; unfold x; omega))
      · exact long i le_rfl lt
    have fin := w.first_stop ix ex first g eq miss ha
    exact w.no_inner ix h ex tg front lb mem first ha eq miss ((g.valid x).bar _ first.1) len late
      (fin.trans_le (by omega))
  obtain ⟨b,H,K,R,hb,pair,near,far,_⟩ := ha.hidden_pair hn old sub F G
  have dec : (g.v x).w = H++ten b++K++ten b++R := eq.trans pair
  have seq (j : ℕ) (lo : i ≤ j) (hi : j ≤ N) :
      ((g.v x).s j).start ≤ F.length ∨ j=N ∧ ((g.v x).s j).start ≤ F.length+a.length := by
    induction j,lo using Nat.le_induction with
    | base => exact .inl base
    | succ j lo ih =>
      have hj : On N j := ⟨by omega,by omega⟩
      have hj' : On N (j+1) := ⟨by omega,hi⟩
      have prev := (ih hj.2).resolve_right (fun e => by omega)
      have bound := ((g.valid x).bar j hj).stop_in_power (z:=0) (h:=10)
        ha old sub eq (by simpa only [Nat.add_zero]) (by omega)
      have before : ((g.v x).s j).stop ≤ H.length := by omega
      by_cases early : ((g.v x).s (j+1)).start ≤ F.length
      · exact .inl early
      have cur := (g.valid x).bar _ hj'
      have fin : ((g.v x).s (j+1)).stop < F.length+10*a.length := by
        by_contra! wide
        have late : F.length+8*a.length < ((g.v x).s (j+1)).start := by
          by_contra! cut
          have := cur.stop_in_power (z:=8*a.length) (h:=10) ha old sub eq cut (by omega)
          omega
        have after : (H++ten b++K++ten b).length ≤ ((g.v x).s (j+1)).start := by omega
        have len : Square.Rich (nextRoots T hn) (g.v x).w (p (j+1)) ((g.v x).s (j+1)) := by
          rcases hi.eq_or_lt with e|lt
          · rw [e] at after ⊢
            exact g.view_shield ix last hj e (Q:=K++ten b++R) (by
              simp only [dec,List.append_assoc]) hb before (by
                rw [List.length_append,List.length_append] at after
                omega)
          exact long _ (by omega) lt
        obtain ⟨_,m₁⟩ := ct.visible il h hf.force_valid fixed u first lb lo (by omega)
        obtain ⟨_,m₂⟩ := ct.next_visible il forward h hj hj'
          (h.sound tg hf.force_valid fixed u first lo (by omega))
          (by change ((g.v x).s j).stop ≤ ((g.v x).s (j+1)).start; simp only [List.length_append] at after;omega) len
        exact ct.no_doors h hl m₁ m₂ (h.sound tg hf.force_valid fixed u first lo (by omega))
          dec hb hb before after
      have short : ¬Square.Rich (nextRoots T hn) (g.v x).w (p (j+1)) ((g.v x).s (j+1)) :=
        (fun len => w.no_inner ix h ex tg front lb mem first ha eq miss cur len
          (lt_of_not_ge early) fin)
      have end' := hi.eq_or_lt.resolve_right (fun lt => short (long _ (by omega) lt))
      refine .inr ⟨end',?_⟩
      rw [end'] at short fin ⊢
      exact g.short_end_le ix hj last end' eq ha.1.length_pos prev short fin
  have end' : ((g.v x).s N).start ≤ F.length+a.length := by
    rcases seq N li le_rfl with small|⟨_,small⟩ <;> omega
  have endw := ((g.valid x).bar _ last).stop_in_power (z:=a.length) (h:=10)
    ha old sub eq end' (by omega)
  change ((g.v x).s N).stop < _
  omega

end TailChart
end Burnside253.Paths.Hub
end

-- Burnside253/ViewFinish
section
-- SPDX-License-Identifier: GPL-3.0-only




/-! IH12 for the computed normal form. The only tower used below
ends at the preceding rank k. -/
namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Track
open Square (Bar Span)
open Burnside253.Step (withRoots)
open Descending (Chain State entry live site flat)
variable {m n k N M i j t d b r : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {P Q L U V F G a : Wd m} {O O' Y : Config m} {p q v : ℕ → ℕ} {A B C : Chain}
    {g : Cube T (withRoots T) hn N p O} {f : Cube T (withRoots T) hn M q O'}

namespace TailChart
variable (w : TailChart T P L U V) (ix : Index (nextRoots T hn) N p O)
   (iy : Index (nextRoots T hn) M q O') (h : Records g A) (hf : Records f B)
   (ex : O.w = T.can k P) (ey : O'.w = P++Q)
   (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
   (tf : ∀ j, live B j → (entry B j).tie = f.priority listCode j)

include w ix h ex tg

theorem prefix_solved (front : ∀ d, Forward ix d) [Burnside253.Paths.Hub.Stable T] (lb : 191 ≤ n) (mem : P++Q ∈ Decided.fixedWords T) :
    PrefixCut T P (g.v (Incoming.solve A n)).w := by
  by_contra bad
  obtain ⟨i,first,a,F,G,ha,_,eq,miss,_⟩ :=
    (w.failure_iff ix ex (Incoming.solve A n) g).mp bad
  have last : On N N := ⟨first.1.1.trans_le first.1.2,le_rfl⟩
  have limit := w.end_bound ix h ex tg front lb mem first ha eq miss
  have old := (g.valid (Incoming.solve A n)).can
  have sub : ten a <:+: (g.v (Incoming.solve A n)).w := ⟨F,G,eq.symm⟩
  obtain ⟨b,hb,⟨j,part⟩,_⟩ := ha.hidden_root hn old sub
  obtain ⟨fresh,W,hw,occ⟩ := ha.phase_old hn old sub j
  obtain ⟨D,E,cut⟩ := rotation_infix a j 6
  obtain ⟨H,K,piece⟩ := part
  let R := (List.replicate 5 (a.rotate j)).flatten
  have dec : (g.v (Incoming.solve A n)).w =
      (F++(List.replicate 3 a).flatten++D++H)++ten b++(K++R++(E++G)) := by
    have six : (List.replicate 6 (a.rotate j)).flatten = H++ten b++K++R := by
      rw [piece]
      rfl
    rw [eq,ten,show 10=3+(6+1) by decide,flatten_replicate_add,← cut,six]
    simp only [ten,List.append_assoc]
  obtain ⟨Z,back,le⟩ := g.view_right last dec hb (by
    simp only [List.length_append,length_flatten_replicate]
    omega)
  have alloff := w.seal_five mem ix h ex tg last front fresh hw occ hb ⟨H,K,piece⟩
    (F:=Z++K) (G:=E++G) (d:=5) (by simp only [back,R,List.append_assoc])
    (by rw [List.length_append];omega) le_rfl
  have on := first.2.1
  rw [alloff] at on
  exact Bool.noConfusion on

end TailChart

open Action

theorem prefix_normal227 [Burnside253.Paths.Hub.Stable T] (lb : 191 ≤ n) (odd : n%2 = 1)
    (sel : Selection.UpTo T k) (pos : 0 < k) (mem : P++Q ∈ Decided.fixedWords T)
    (gate : Mix T ∨ 210 ≤ n) :
    PrefixCut T P (Decided.rule227 lb T P) := by
  obtain ⟨W,U,V,t⟩ := TailChart.exists_cut (by omega) mem (List.prefix_append P Q)
  have c := t.output227 lb odd sel pos mem gate
  obtain ⟨N,p,O,A,g,ix,ex,h,tg,front⟩ := flex_front (by omega) (c.input (by omega))
  have e := (Computed.make g ix h tg).functional c ex
  rw [←e]
  exact t.prefix_solved ix h ex tg front (by omega) mem

end Burnside253.Paths.Hub
end

-- Burnside253/Products227
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Exactly one missing induction hypothesis. Products227 uses only
literal cuts, while IH10At is the original decomposition statement. -/
namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Action
open Burnside253.Step (withRoots)
open Decided (fixedWords rule227)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}

def Products227 (lb : 191 ≤ n) (T : TowerFull m n 10 0 (k : ℕ∞)) : Prop :=
  ∀ A B, A ∈ fixedWords T → B ∈ fixedWords T → T.can k (A++B) ∉ fixedWords T →
    ProductCut T A B (rule227 lb T (A++B))

def IH10At (lb : 191 ≤ n) (T : TowerFull m n 10 0 (k : ℕ∞)) : Prop :=
  ∀ A B, A ∈ fixedWords T → B ∈ fixedWords T →
    ∃ d : Dec10 m, d.Holds n 10 0 (setData T (withRoots T)).Rel (rule227 lb T) (k+1) A B

theorem products_local_iff [Splice6 T] [Burnside253.Paths.Hub.Stable T] (lb : 191 ≤ n) (odd : n%2 = 1) (sel : Selection.UpTo T k)
    (pos : 0 < k) (gate : Mix T ∨ 210 ≤ n) :
    Products227 lb T ↔ Local T {carrier T (fixedWords T) with can := rule227 lb T} := by
  have c := (Decided.fixed_spec227 lb odd sel pos).1
  constructor
  · intro pr
    constructor
    · intro A B ha hb bad
      exact (middle_iff_old _ _ (c.ih2 ha) (c.ih2 hb)).mpr (pr A B ha hb bad)
    · rintro A P mem ⟨Q,rfl⟩ _
      exact tail_free_iff.mpr (prefix_normal227 lb odd sel pos mem gate)
    · intro a pa cy fresh
      have ha : NewFree T a := ⟨pa,cy,fresh⟩
      exact ⟨fun _ _ _ _ x y _ => fixed_join227 lb ha x y le_rfl,
        fun _ _ x _ => fixed_join227 (d:=11) lb ha x x (by decide)⟩
  · intro loc A B ha hb bad
    exact (middle_iff_old _ _ (c.ih2 ha) (c.ih2 hb)).mp (loc.middle A B ha hb bad)

theorem products_iff_ih10 [Burnside253.Paths.Hub.Stable T] (lb : 191 ≤ n) (odd : n%2 = 1) (sel : Selection.UpTo T k)
    (pos : 0 < k) : Products227 lb T ↔ IH10At lb T := by
  have c := (Decided.fixed_spec227 lb odd sel pos).1
  constructor
  · intro pr A B ha hb
    refine c.three ?_ ha hb
    intro X Y hx hy
    by_cases old : T.can k (X++Y) ∈ fixedWords T
    · exact Middle.of_holds (c.product_old hx hy old)
    exact (middle_iff_old _ _ (c.ih2 hx) (c.ih2 hy)).mpr (pr X Y hx hy old)
  · intro ih A B ha hb _
    obtain ⟨d,h⟩ := ih A B ha hb
    exact (middle_iff_old T {carrier T (fixedWords T) with can := rule227 lb T}
      (c.ih2 ha) (c.ih2 hb)).mp (Middle.of_holds (d:=d) h)

end Burnside253.Paths.Hub
end

-- Burnside253/NearSix
section
-- SPDX-License-Identifier: GPL-3.0-only






namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Burnside253.Step (withRoots)
open Descending (Chain entry live)
open Decided (fixedWords)
variable {m n k N i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {X : Config m} {p : ℕ → ℕ} {L U W Z a b H : Wd m} {A : Chain}
    {g : Cube T (withRoots T) hn N p X}

def QuietPowers (T : TowerFull m n 10 0 (k : ℕ∞)) (a : Wd m) (d : ℕ) : Prop :=
  ∀ ⦃b⦄, b ∈ roots (withRoots T) n → ∀ ⦃V⦄, FracPower a V → FracPower b V → V.length < d*b.length

theorem QuietPowers.rotate {d : ℕ} (h : QuietPowers T a d) (j : ℕ) : QuietPowers T (a.rotate j) d :=
  fun _ hb _ fr => h hb (S44b.frac_of_rotate j fr)

theorem QuietPowers.outside (h : QuietPowers T a 37)
    (ix : Index (nextRoots T hn) N p X) (ex : X.w=L++(List.replicate 6 a).flatten++U)
    (hi : On N i) (st : L.length ≤ (X.s i).start) (en : (X.s i).stop ≤ L.length+6*a.length) :
    False := by
  obtain ⟨u,hit,s,_⟩ := ix.label hi
  have good := Marks.mem_iff.mp hit
  have start : (X.s i).start = u.start := by rw [s];rfl
  have stop : (X.s i).stop=u.stop := by rw [s];exact Nat.add_sub_of_le good.run.order
  obtain ⟨z,hz,r,line⟩ := good.current
  let A := (List.replicate 6 a).flatten
  let V := (A.drop (u.start-L.length)).take (u.stop-u.start)
  have len : V.length = u.stop-u.start := by
    unfold V A
    rw [List.length_take,List.length_drop,length_flatten_replicate]
    omega
  have fa : FracPower a V :=
    ⟨6,(List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix⟩
  have fb : FracPower z V := by
    apply fracPower_of_letters ((nextRoots T hn).primitive _ hz).length_pos (ρ:=r+u.start)
    intro t ht
    rw [len] at ht
    have bound : u.start-L.length+t < A.length := by unfold A;rw [length_flatten_replicate];omega
    unfold V
    rw [List.getElem?_take_of_lt ht,List.getElem?_drop,←at_middle L A U bound]
    have rd := good.run
    rw [ex,line] at rd
    unfold A
    rw [show L.length+(u.start-L.length+t)=u.start+t by omega,rd.at_pos _ (by omega) (by omega),lineOf_pw]
    simp only [Nat.add_assoc]
  rw [nextRoots_eq T (withRoots T) hn rfl] at hz
  have long := good.long
  rw [line] at long
  have small := h hz fa fb
  rw [len] at small
  change u.start+45*z.length ≤ u.stop at long
  omega

theorem Records.quiet_six [Stable T] (h : Records g A)
    (mix : Splice6 T) (lb : 191 ≤ n) (ix : Index (nextRoots T hn) N p X)
    (front : ∀ d, Forward ix d)
    (ha : NewFree T a) (fixed : Z ∈ fixedWords T) (sub : ten a <:+: Z)
    (ex : X.w = L++(List.replicate 6 a).flatten++U)
    (other : joinAt a 6 L W ∈ fixedWords T)
    (head : On N i) (bound : (X.s i).start ≤ L.length+4*a.length)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (quiet : QuietPowers T a 37) (hb : Selection.Root T k b) (phase : a=ten b++H) :
    Incoming.solve A n i = false := by
  have old := (TailChart.fixed_strip (by omega) fixed).1
  have edge {j : ℕ} (hj : On N j) (start : (X.s j).start ≤ L.length+4*a.length) :
      (X.s j).start < L.length := by
    by_contra! bad
    have en := ix.stop_in_power (z:=4*a.length) ha old sub ex hj start (by omega)
    exact quiet.outside ix ex hj bad (by omega)
  obtain ⟨t,it,ot,first,last⟩ := Index.final_before X head (edge head (by omega)).le
  have en := ix.stop_in_power (z:=0) ha old sub ex ot (by simpa using first) (by omega)
  apply Incoming.segment_zero (h.isOn.mpr ot) _ _ head.1 it
  · intro v lv vt
    have hv : On N v := ⟨lv,vt.trans ot.2⟩
    have := (ix.le_start hv ot).mp vt
    have := ix.le_stop hv ot vt
    exact mix_left mix h ix front tg lb ha fixed sub other ex hv (by omega)
  left
  by_cases nxt : On N (t+1)
  swap
  · exact .inl (fun e => nxt (h.isOn.mp e))
  have far : L.length+4*a.length < (X.s (t+1)).start := by
    by_contra! bad
    have := edge nxt bad
    have := last nxt
    omega
  let P := L++a++a
  have split : X.w = P++ten b++H++ten b++(H++a++a++U) := by
    simp only [ex,P,phase,List.replicate_succ,List.flatten_cons,List.replicate_zero,
      List.flatten_nil,List.append_nil,List.append_assoc]
  have size := congrArg List.length phase
  rw [List.length_append] at size
  exact (h.silent_pair ot nxt split hb hb (by unfold P;rw [List.length_append,List.length_append];omega)
    (by simp only [P,List.length_append];omega)).1

#print axioms Records.quiet_six
end Burnside253.Paths.Track
end
