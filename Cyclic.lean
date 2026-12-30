module
public import CyclicBase

@[expose] public section

-- Burnside253/RepeatFrame
section
-- SPDX-License-Identifier: GPL-3.0-only






namespace Burnside253.Repeat
open BurnsideOdd BurnsideOdd.S72 BurnsideOdd.S72c BurnsideOdd.Ind
open FreeGroup (invRev)
open Pack10 Paths
variable {m n i : ℕ} {T : TowerFull m n 10 0 (i : ℕ∞)} {D : RankData m}
variable {a b A B E F H J L P Q R U V W X Y Z : Wd m}

/-!
A descent argument on repeated old periods.  We reserve H = b^10
before the part U = b^(k-10) that is always turned.  Once the old
periods longer than n-42 have been excluded, these turns all have
type 2. The two resulting ends cost 10 each and two cuts cost 10
each. If only a proper suffix of H survives, there is no final
cut before that suffix. We transfer nine units of this saving
to the next turn. If H survives intact, the next occurrence
already has ten extra periods and no credit is needed.

All lifts of words, including the intermediates, are taken in the
old rank. Neither the next canonicalization nor IH 13 of the next rank
is used in the descent.
-/
variable {k d : ℕ}

abbrev Vw (T : TowerFull m n 10 0 (i : ℕ∞)) (D : RankData m) :=
  (setData T D).toTower
abbrev current (T : TowerFull m n 10 0 (i : ℕ∞)) (D : RankData m) :=
  Rt (Vw T D) (i+1)

abbrev prod (W : Wd m) (j : ℕ) := (List.replicate j W).flatten

/-- The prepared periodic window H U Z and its old root b. -/
structure Frame (T : TowerFull m n 10 0 (i : ℕ∞)) (D : RankData m)
    (b H U Z : Wd m) (k d : ℕ) : Prop where
  lower : 176 ≤ n
  sel : D.Rel = Selection.nextRel T i
  root : Selection.Root T i b
  sum : k+d=n
  spare : 42 ≤ d
  gap : d+42 < k
  front : H = prod b 10
  body : U = prod b (k-10)
  not_full : ¬ FracPower b (H++U++Z)
  live : FreeGroup.mk (H++U++Z) ^ n ∉ relN (Vw T D).Rel (i+1)
  bound : ∀ j, Bounded (Vw T D) (i+1) (n-42) (prod (H++U++Z) j)

theorem root_independent {T : TowerFull m n 10 0 (i : ℕ∞)} {D : RankData m}
    (one : 1 ≤ n) (sel : D.Rel = Selection.nextRel T i) :
    Independent (Vw T D) i := by
  intro a ha b hb sub
  have root {x : Wd m} (hx : x ∈ current T D) : Selection.Root T i x := by
    change prod x n ∈ (setData T D).Rel (i+1) at hx
    rwa [setData_rel_succ T D,sel,Selection.root_iff one] at hx
  exact (root hb).excludes (root ha) ⟨0,by rw [List.rotate_zero];exact sub⟩

namespace Frame

variable (w : Frame T D b H U Z k d)
include w

theorem rel : (Vw T D).Rel (i+1) = Selection.nextRel T i :=
  (setData_rel_succ T D).trans w.sel

theorem one : 1 ≤ n := by have := w.lower; omega

theorem ih3 : (Vw T D).IH3At (i+1) :=
  Selection.next_ih3 _ w.one le_rfl (fun _ hj => setData_rel_of_le T D hj) w.rel

theorem rot : ∀ a ∈ current T D, ∀ j, a.rotate j ∈ current T D :=
  rt_rot _ w.ih3

theorem member : b ∈ current T D := by
  change prod b n ∈ (Vw T D).Rel (i+1)
  rw [w.rel]
  exact ⟨b,w.root,rfl⟩

theorem whole : H++U = prod b k := by
  have := w.gap
  rw [w.front,w.body]
  unfold prod
  rw [← flatten_replicate_add, show 10+(k-10)=k by omega]

theorem h_size : H.length = 10*b.length := by
  rw [w.front,length_flatten_replicate]

theorem u_size : U.length + 10*b.length = k*b.length := by
  have := w.gap
  rw [w.body,length_flatten_replicate,← Nat.add_mul,show k-10+10=k by omega]

theorem u_long : 11*b.length ≤ U.length := by
  have := w.u_size
  have big := Nat.mul_le_mul_right b.length (show 22 ≤ k by have := w.gap; omega)
  omega

theorem h_start : b <+: H := by
  rw [w.front]
  simpa only [List.replicate_one,List.flatten_singleton] using S41.pow_prefix_pow b (by decide : 1≤10)

theorem u_start : b <+: U := by
  rw [w.body]
  have := w.gap
  simpa only [List.replicate_one,List.flatten_singleton] using S41.pow_prefix_pow b (by omega : 1≤k-10)

theorem no_lap {j : ℕ} (read : FracPower b X) (sub : X <:+: prod (H++U++Z) j) :
    X.length < (H++U++Z).length + b.length := by
  by_contra! bad
  obtain ⟨c,s,e⟩ := fw_power w.root.prim (ne_nil_of_pow_not_mem w.live) read sub bad
  apply w.live
  rw [e]
  exact pow_mem_of_root le_rfl (w.rot b w.member c)

/-- Since U starts in the fixed phase, any b-reading extending U to
the right can be prepended by the ten periods of H. -/
theorem add_front (read : FracPower b (U++Y)) : FracPower b (H++U++Y) := by
  obtain ⟨j,t,pre⟩ := S44b.frac_prefix_rot w.root.prim.length_pos read
  have h := (w.u_start.trans (List.prefix_append _ _)).trans pre
  have eq : b = b.rotate j := by
    have g : b.rotate j <+: prod (b.rotate j) (t+1) := by
      simpa only [List.replicate_one,List.flatten_singleton] using
        S41.pow_prefix_pow (b.rotate j) (by omega : 1 ≤ t+1)
    exact (List.prefix_of_prefix_length_le (h.trans (S41.pow_prefix_pow _ (Nat.le_succ _))) g
      (by simp only [List.length_rotate,Nat.le_refl])).eq_of_length (by rw [List.length_rotate])
  rw [←eq] at pre
  obtain ⟨R,hr⟩ := pre
  exact ⟨10+t,[],R,by rw [List.nil_append,List.append_assoc _ U Y,
    List.append_assoc,hr,w.front,flatten_replicate_add]⟩

/-- A reading reaching into the next reserve would cover the
entire rotation. The separate wrap argument excludes that event. -/
theorem right_room (read : FracPower b (U++Y)) (pre : Y <+: Z++H++F) :
    Y.length < Z.length := by
  by_contra! bad
  have f : Z <+: Y := List.prefix_of_prefix_length_le
    ((List.prefix_append Z H).trans (List.prefix_append _ _)) pre bad
  obtain ⟨Q,hq⟩ := f
  exact w.not_full (Sec72.fracPower_infix (w.add_front read)
    (show H++U++Z <+: H++U++Y from ⟨Q,by simp only [List.append_assoc, ← hq]⟩).isInfix)

end Frame
end Burnside253.Repeat
end

-- Burnside253/RepeatShield
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Left extensions of a marked occurrence before and after a turn. -/
namespace Burnside253.Repeat
open BurnsideOdd BurnsideOdd.S72 BurnsideOdd.S72c BurnsideOdd.Ind
open FreeGroup (invRev)
open Pack10 Paths
variable {m n i : ℕ} {T : TowerFull m n 10 0 (i : ℕ∞)} {D : RankData m}
variable {a b A B E F H J L P Q R U V W X Y Z : Wd m}
variable {k d budget : ℕ}

/-- Of any leftward continuation, at most eleven periods need
come from outside the original rotation preceding the cut. -/
def Shield (b H U Z P : Wd m) : Prop :=
  ∀ X, X <:+ P → FracPower b X →
    ∃ J, J <:+ X ∧ J <:+ H++U++Z++H ∧ X.length ≤ J.length + 11*b.length

/-- Exclude the last reserve from the score. Whenever only a
proper suffix of H survives, nine units of budget are still unused. -/
def Protected (S : Set (Wd m)) (b H U Z P : Wd m) (budget : ℕ) : Prop :=
  Shield b H U Z P ∧ ∃ L J, P=L++J ∧ J <:+ H ∧ 0 < J.length ∧
    score S L ≤ budget ∧ (J = H ∨ score S L + 9 ≤ budget)

namespace Frame

variable (w : Frame T D b H U Z k d)
include w

theorem start (L : Wd m) :
    Protected (current T D) b H U Z (L++(H++U++Z)++H) (score (current T D) (L++(H++U++Z))) := by
  refine ⟨?_,_,_,rfl,List.suffix_refl _,by rw [w.h_size];have := w.root.prim.length_pos;omega,le_rfl,Or.inl rfl⟩
  intro X suf read
  have tail : H++U++Z++H <:+ L++(H++U++Z)++H := ⟨L,by rw [← List.append_assoc]⟩
  by_cases le : X.length ≤ (H++U++Z++H).length
  · exact ⟨X,List.suffix_refl _,List.suffix_of_suffix_length_le suf tail le,by omega⟩
  have read' := Sec72.fracPower_infix read (List.suffix_of_suffix_length_le tail suf (by omega)).isInfix
  have g : H++U++Z++H <:+: prod (H++U++Z) 2 := by
    rw [prod,S41.pow_two]
    exact (show H++U++Z++H <+: (H++U++Z)++(H++U++Z) from ⟨U++Z,by simp only [List.append_assoc]⟩).isInfix
  have := w.no_lap read' g
  rw [List.length_append] at this
  have := w.h_size
  omega

/-- A b-reading and a reading of b in the reverse orientation
cannot share one whole period in any rotations. -/
theorem opposed (r : FracPower b X) (s : FracPower b (invRev X)) : X.length < b.length := by
  by_contra! lt
  let Y := X.take b.length
  have y : Y.length=b.length := by rw [List.length_take,Nat.min_eq_left lt]
  have sub : Y <:+: X := (List.take_prefix ..).isInfix
  obtain ⟨i,ei⟩ := Sec72.eq_rotate_pow_of_frac (k:=1)
    (Sec72.fracPower_infix r sub) (by omega)
  obtain ⟨j,ej⟩ := Sec72.eq_rotate_pow_of_frac (k:=1)
    (Sec72.fracPower_infix s (S41.infix_invRev sub)) (by rw [FreeGroup.invRev_length]; omega)
  simp only [List.replicate_one,List.flatten_singleton] at ei ej
  apply Hub.rotate_ne_invRev w.root.prim w.root.red i j
  rw [←ei,←ej,FreeGroup.invRev_invRev]

theorem reverse_suffix (g : FracPower b (invRev V)) (long : b.length ≤ V.length)
    (sx : X <:+ P++V) (read : FracPower b X) : X.length < b.length := by
  have t := List.suffix_append P V
  rcases le_total X.length V.length with l|l
  · exact w.opposed read (Sec72.fracPower_infix g
      (S41.infix_invRev (List.suffix_of_suffix_length_le sx t l).isInfix))
  have f := w.opposed (Sec72.fracPower_infix read
    (List.suffix_of_suffix_length_le t sx l).isInfix) g
  omega

theorem reverse_tail (g : FracPower b (invRev V)) (long : b.length ≤ V.length)
    (e : Sec72.Free (current T D) 10 E)
    (sx : X <:+ P++V++E) (read : FracPower b X) : X.length < 11*b.length := by
  obtain ⟨Y,h⟩ := sx
  rcases List.append_eq_append_iff.mp h with ⟨J,h1,h2⟩|⟨J,h1,h2⟩
  · have u := w.reverse_suffix g long (show J <:+ P++V from ⟨Y,h1.symm⟩)
      (Sec72.fracPower_infix read (show J <+: X from ⟨E,h2.symm⟩).isInfix)
    have b := Sec72.Free.bnd w.rot w.member e E List.infix_rfl
      (Sec72.fracPower_infix read (show E <:+ X from ⟨J,h2.symm⟩).isInfix)
    rw [h2,List.length_append]
    omega
  · have b := Sec72.Free.bnd w.rot w.member e X (show X <:+ E from ⟨J,h2.symm⟩).isInfix read
    omega

theorem shield_after (g : FracPower b (invRev V)) (long : b.length ≤ V.length)
    (e : Sec72.Free (current T D) 10 E)
    (sub : R <:+ Z++H) : Shield b H U Z (P++V++E++R) := by
  intro X suf read
  have tail : R <:+ H++U++Z++H := sub.trans ⟨H++U,by simp only [List.append_assoc]⟩
  obtain ⟨Y,h⟩ := suf
  rcases List.append_eq_append_iff.mp h with ⟨J,h1,h2⟩|⟨J,h1,h2⟩
  · have u := w.reverse_tail g long e (show J <:+ P++V++E from ⟨Y,h1.symm⟩)
      (Sec72.fracPower_infix read (show J <+: X from ⟨R,h2.symm⟩).isInfix)
    exact ⟨R,⟨J,h2.symm⟩,tail,by rw [h2,List.length_append];omega⟩
  exact ⟨X,List.suffix_refl _,(show X <:+ R from ⟨J,h2.symm⟩).trans tail,by omega⟩

/-- A maximal extension still leaves room for a type-2 turn. -/
theorem room (sh : Shield b H U Z P) (suf : X <:+ P)
    (pre : Y <+: Z++H++F) (r : FracPower b (X++U++Y)) :
    (X++U++Y).length+31*b.length ≤ n*b.length := by
  have right := w.right_room (F:=F) (Sec72.fracPower_infix r
    (show U++Y <:+ X++U++Y from ⟨X,by simp only [List.append_assoc]⟩).isInfix) pre
  have ry : Y <+: Z++H := List.prefix_of_prefix_length_le pre (List.prefix_append ..)
    (by rw [List.length_append,w.h_size]; omega)
  obtain ⟨J,jx,jp,ll⟩ := sh X suf (Sec72.fracPower_infix r (List.infix_append_left.trans List.infix_append_left))
  have mid : FracPower b (J++U++Y) := by
    obtain ⟨A,e⟩ := jx
    exact Sec72.fracPower_infix r (show J++U++Y <:+ X++U++Y from ⟨A,by simp only [← List.append_assoc,e]⟩).isInfix
  have sub : J++U++Y <:+: prod (H++U++Z) 3 := by
    obtain ⟨A,e⟩ := jp
    obtain ⟨B,g⟩ := ry
    refine ⟨A,B++U++Z,?_⟩
    rw [prod,Sec72.flatten_replicate_succ,S41.pow_two]
    simp only [List.append_assoc]
    simp only [List.append_assoc] at e g
    rw [←List.append_assoc A,e]
    simp only [List.append_assoc]
    rw [←List.append_assoc Y,g]
    simp only [List.append_assoc]
  have cap := w.bound 3 b _ w.member mid sub
  have z : (n-42)*b.length+42*b.length=n*b.length := by
    have := w.lower
    rw [← Nat.add_mul,show n-42+42=n by omega]
  simp only [List.length_append] at cap ⊢
  omega

end Frame
end Burnside253.Repeat
end

-- Burnside253/RepeatChoice
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Extending U on the prescribed phase and protecting the next cut. -/
namespace Burnside253.Repeat
open BurnsideOdd BurnsideOdd.S72 BurnsideOdd.S72c BurnsideOdd.Ind
open FreeGroup (invRev)
open Pack10 Paths
variable {m n i : ℕ} {T : TowerFull m n 10 0 (i : ℕ∞)} {D : RankData m}
variable {a b A B E F H J L P Q R U V W X Y Z : Wd m}
variable {k d budget : ℕ}

namespace Frame
variable (w : Frame T D b H U Z k d)
include w

theorem chosen (p : Protected (current T D) b H U Z P budget)
    (can : P++U++(Z++H++F) ∈ T.Can i) :
    ∃ L X Y Q a S,
      score (current T D) L ≤ budget ∧ P = L++X ∧ Z++H++F = Y++Q ∧
      Ready T D L (X++U++Y) Q a S ∧ a.length = b.length ∧
      U++Y++S++X = prod b n ∧ Y.length < Z.length ∧ 0 < X.length ∧
      (10*b.length ≤ X.length ∨ score (current T D) L + 9 ≤ budget) := by
  obtain ⟨sh,L,J,eq,jh,positive,sc,carry⟩ := p
  have read : FracPower b (J++U) := by
    obtain ⟨B,e⟩ := jh
    exact ⟨k,B,[],by rw [List.append_nil,←List.append_assoc,e]; exact w.whole⟩
  let C := (Vw T D).ctxS (i+1) 10
  have base : C.IsFrac (J++U) := ⟨b,w.member,read⟩
  obtain ⟨L',X',Y,Q,e,g,occ⟩ := extend_occ C L (J++U) (Z++H++F) base
  let X := X'++J
  have lx : P=L'++X := by rw [eq,e,List.append_assoc]
  have u : score (current T D) L' ≤ budget :=
    (mono _ (show L' <+: L from ⟨X',e.symm⟩).isInfix).trans sc
  have hm : C.MaxOcc L' (X++U++Y) Q := by
    unfold X; rw [List.append_assoc X' J]; exact occ
  obtain ⟨c,hc,fr⟩ := hm.1
  have cr := (at_root w.sel w.one).mp hc
  have pu : U <+: prod b n := by
    have := w.sum
    rw [w.body]; exact S41.pow_prefix_pow b (by omega)
  obtain ⟨S0,pre⟩ := pu
  obtain ⟨_,_,_,read',_⟩ := align w.one w.root cr
    (show []++U++S0=prod b n by simpa using pre) w.u_long fr
  have room := w.room sh (show X <:+ P from ⟨L',lx.symm⟩) (show Y <+: Z++H++F from ⟨Q,g.symm⟩) read'
  obtain ⟨j,N,hj⟩ := S44b.frac_prefix_rot w.root.prim.length_pos read'
  let a := b.rotate j
  have aa := w.root.rotate w.one le_rfl j
  have eqb : a.length=b.length := List.length_rotate _ _
  obtain ⟨S,es⟩ : X++U++Y <+: prod a n := S44b.prefix_pow_comparable hj
    (List.prefix_refl _) (by rw [length_flatten_replicate,eqb];omega)
  have eqp : U++Y++S++X=prod (a.rotate X.length) n := by
    rw [prod,←L515.pow_rotate aa.prim.length_pos]; change _=(prod a n).rotate X.length; rw [←es]
    simp only [List.append_assoc]
    rw [List.rotate_append_length_eq]
    simp only [List.append_assoc]
  have same : b = a.rotate X.length := coincident w.root (aa.rotate w.one le_rfl X.length)
    (show U <+: prod b n from ⟨S0,pre⟩) (by change U <+: prod (a.rotate X.length) n; rw [←eqp];exact ⟨Y++S++X,by simp only [List.append_assoc]⟩)
    w.u_long
  have yr := w.right_room (F:=F) (Y:=Y) (Sec72.fracPower_infix read'
    (show U++Y <:+ X++U++Y from ⟨X,by simp only [List.append_assoc]⟩).isInfix) ⟨Q,g.symm⟩
  refine ⟨L',X,Y,Q,a,S,u,lx,g,⟨?_,aa,hm,es,?_,?_⟩,eqb,?_,yr,by unfold X; rw [List.length_append];omega,?_⟩
  · rw [lx,g] at can
    simpa only [List.append_assoc] using can
  · rw [eqb,List.length_append,List.length_append]
    have := w.u_long
    omega
  · rw [eqb];omega
  · conv => rhs; rw [same]
    exact eqp
  · rcases carry with full|credit
    · left
      unfold X
      rw [List.length_append,full,w.h_size]
      omega
    · right
      have := mono (current T D) (show L' <+: L from ⟨X',e.symm⟩).isInfix
      omega

theorem free_side (side : ((Vw T D).ctxS (i+1) 10).Side X) :
    Sec72.Free (current T D) 10 X := by
  intro a ha sub
  have r := (selected_axioms w.one w.sel).runs side ha
    (show FracPower a (prod a 10) from ⟨10,List.infix_rfl⟩) sub
  change (prod a 10).length < 10*a.length at r
  rw [length_flatten_replicate] at r
  omega

theorem remaining (eq : Z++H++F = Y++E++Q) (small : Y.length < Z.length)
    (free : Sec72.Free (current T D) 10 E) :
    ∃ R, Q=R++F ∧ R <:+ Z++H ∧ 0 < R.length := by
  have impossible (J : Wd m) (h : Y++E = Z++H++J) : False := by
    have p : (prod b 10) <:+ H := by
      rw [w.front]
      
    have s := p.trans (List.suffix_append Z H)
    have s' : (prod b 10)++J <:+ Y++E := by
      obtain ⟨A,e⟩ := s
      exact ⟨A,by rw [←List.append_assoc,e,h]⟩
    have sub : (prod b 10)++J <:+ E := by
      apply List.suffix_of_suffix_length_le s' (List.suffix_append ..)
      have l := congrArg List.length h
      rw [List.length_append,List.length_append,List.length_append,w.h_size] at l
      rw [List.length_append,length_flatten_replicate]
      omega
    exact (free _ w.member ((List.prefix_append _ _).isInfix.trans sub.isInfix)).elim
  rcases List.append_eq_append_iff.mp eq with ⟨J,h,f⟩|⟨R,h,f⟩
  · exact (impossible J h).elim
  refine ⟨R,f,⟨_,h.symm⟩,?_⟩
  by_contra! bad
  have : R=[] := List.eq_nil_of_length_eq_zero (by omega)
  subst R
  exact impossible [] (by simpa using h.symm)

end Frame
end Burnside253.Repeat
end

-- Burnside253/RepeatStep
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! One insertion in the old group and its exact amortized cost. -/
namespace Burnside253.Repeat
open BurnsideOdd BurnsideOdd.S72 BurnsideOdd.S72c BurnsideOdd.Ind
open FreeGroup (invRev)
open Pack10 Paths
variable {m n i : ℕ} {T : TowerFull m n 10 0 (i : ℕ∞)} {D : RankData m}
variable {a b A B E F H J L P Q R U V W X Y Z : Wd m}
variable {k d budget : ℕ}

/-- The reversed block costs at most d-9 after the reserve credit.
The two sides and two cuts together cost at most 40. -/
noncomputable def toll (S : Set (Wd m)) (Z : Wd m) (d : ℕ) :=
  score S Z + d + 31

namespace Frame
variable (w : Frame T D b H U Z k d)
include w

theorem cheap : toll (current T D) Z d < score (current T D) (H++U++Z) := by
  have lo : k-10 ≤ score (current T D) (H++U) := by
    rw [w.whole]
    exact Pack10.full w.rot w.member w.root.prim k
  have h := Pack10.add (current T D) (H++U) Z
  have := w.gap
  unfold toll
  omega

theorem body_score
    (cap : score (current T D) P + score (current T D) V + 9 ≤ budget + d)
    (left : Sec72.Free (current T D) 10 A) (right : Sec72.Free (current T D) 10 E) :
    score (current T D) (P++A++V++E) ≤ budget + d + 21 := by
  have x := Pack10.right w.rot (X:=P) left
  have y := cut w.rot (P++A) V
  have z := Pack10.right w.rot (X:=P++A++V) right
  omega

theorem protect (cap : score (current T D) P + score (current T D) V + 9 ≤ budget + d)
    (fr : FracPower b (invRev V)) (long : b.length ≤ V.length)
    (left : Sec72.Free (current T D) 10 A) (right : Sec72.Free (current T D) 10 E)
    (hz : R <:+ Z++H) (pos : 0 < R.length) :
    Protected (current T D) b H U Z (P++A++V++E++R) (budget + toll (current T D) Z d) := by
  refine ⟨w.shield_after fr long right hz,?_⟩
  have body := w.body_score cap left right
  obtain ⟨B,h⟩ := hz
  rcases List.append_eq_append_iff.mp h with ⟨J,t,e⟩|⟨J,t,e⟩
  · refine ⟨P++A++V++E++J,H,by rw [e,← List.append_assoc],List.suffix_refl _,
      by rw [w.h_size];have := w.root.prim.length_pos;omega,?_,Or.inl rfl⟩
    have cost := cut w.rot (P++A++V++E) J
    have sub := mono (current T D) (show J <:+ Z from ⟨B,t.symm⟩).isInfix
    unfold toll
    omega
  · refine ⟨P++A++V++E,R,rfl,⟨J,e.symm⟩,pos,?_,Or.inr ?_⟩ <;> unfold toll <;> omega

/-- Turn the unique occurrence containing the current U.  The
based insertion is made at the cut just before U.  It does not
depend on how many reserve letters survived the preceding turn. -/
theorem step (p : Protected (current T D) b H U Z P budget)
    (can : P++U++(Z++H++F) ∈ T.Can i) :
    ∃ P', P'++F ∈ T.Can i ∧
      T.toTower.cls i (P++invRev (prod b n)++U++(Z++H)) = T.toTower.cls i P' ∧
      Protected (current T D) b H U Z P' (budget + toll (current T D) Z d) := by
  obtain ⟨L,X,Y,Q,a,S,c,pl,e,h,eqb,r,sz,xpos,carry⟩ := w.chosen p can
  obtain ⟨A,G,B,cor⟩ := h.exists_corresponding w.sel
  obtain ⟨maximal,L',d₁,d₂,d₃,V,e₁,e₂,e₃,Q',N,M,t,eqL,eqR,rfl⟩ := cor
  have left := w.free_side (X:=d₃) ⟨_,_,_,t.triD,.inr (.inr rfl)⟩
  have rem := w.free_side (X:=e₂) ⟨_,_,_,t.triE,.inr (.inl rfl)⟩
  have right := w.free_side (X:=e₃) ⟨_,_,_,t.triE,.inr (.inr rfl)⟩
  obtain ⟨R,rq,tail,pos⟩ := w.remaining
    (show Z++H++F=Y++e₂++Q' by rw [e,t.hR,List.append_assoc]) sz rem
  let P' := L'++d₃++V++e₃++R
  have can' : T.can i (P++invRev (prod b n)++U++(Z++H)++F)=P'++F := by
    have out := t.hres
    change (setData T D).can i _ = _ at out
    rw [setData_can_of_le T D le_rfl,rq] at out
    rw [List.append_assoc _ (Z++H) F,e,pl,←r,based_eq]
    exact out.trans (by unfold P';simp only [List.append_assoc])
  refine ⟨P',can' ▸ T.toTower.can_mem i le_rfl _,?_,?_⟩
  · apply mul_right_cancel (b:=T.toTower.cls i F)
    rw [←T.toTower.cls_append,←T.toTower.cls_append]
    apply (T.toTower.cls_eq_iff le_rfl).mpr
    exact can'.trans (T.toTower.ih6 i le_rfl _ (can' ▸ T.toTower.can_mem i le_rfl _)).symm
  · have t1 := t.hL
    have c' := (mono (current T D) (show L' <+: L from ⟨_,t1.symm⟩).isInfix).trans c
    have len : b.length ≤ V.length := by
      have := (h.margins w.sel t eqL eqR maximal).2.2.2.2.1
      rw [eqb] at this
      omega
    have iv : invRev V <:+: S := by
      have f := S41.infix_invRev (show V <:+: invRev S from ⟨d₂,e₁,t.hv.symm⟩)
      rwa [FreeGroup.invRev_invRev] at f
    have ivf : FracPower b (invRev V) :=
      ⟨n,iv.trans (show S <:+: prod b n from ⟨U++Y,X,r⟩)⟩
    have rev : FracPower (invRev b) V := by
      simpa only [FreeGroup.invRev_invRev] using fracPower_invRev ivf
    have sz1 := iv.length_le
    rw [FreeGroup.invRev_length] at sz1
    have sz2 := congrArg List.length r
    simp only [List.length_append,length_flatten_replicate] at sz2
    have en : n*b.length=k*b.length+d*b.length := by rw [← Nat.add_mul,w.sum]
    have := w.u_size
    have spare := w.spare
    have cap : score (current T D) L' + score (current T D) V + 9 ≤ budget + d := by
      rcases carry with full|credit
      · have rv : score (current T D) V ≤ d-9 := by
          exact raw (Vw T D) w.ih3 (root_independent w.one w.sel) (rt_inv _ w.ih3 _ w.member)
            rev (K:=d) (by rw [FreeGroup.invRev_length];omega)
        omega
      · have rv : score (current T D) V ≤ (d+10)-10 := by
          exact raw_strict (Vw T D) w.ih3 (root_independent w.one w.sel) (rt_inv _ w.ih3 _ w.member)
            rev (K:=d+10) (by rw [FreeGroup.invRev_length,Nat.add_mul];omega)
        have pr := mono (current T D) (show L' <+: L from ⟨_,t1.symm⟩).isInfix
        omega
    exact w.protect cap ivf len left right tail pos

end Frame
end Burnside253.Repeat
end

-- Burnside253/RepeatFamily
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Amortizing successive turns over arbitrarily many copies. -/
namespace Burnside253.Repeat
open BurnsideOdd BurnsideOdd.S72 BurnsideOdd.S72c BurnsideOdd.Ind
open FreeGroup (invRev)
open Pack10 Paths
variable {m n i : ℕ} {T : TowerFull m n 10 0 (i : ℕ∞)} {D : RankData m}
variable {a b A B E F H J L P Q R U V W X Y Z : Wd m}
variable {k d budget : ℕ}

/-- Fixed exterior words witnessing all sufficiently long old powers.
Any excluded initial copies can be moved to the first exterior word. -/
def Recurs (T : TowerFull m n 10 0 (i : ℕ∞)) (W : Wd m) : Prop :=
  ∃ L R : Wd m, ∀ j, L++prod W j++R ∈ T.Can i

/-- A uniform additive constant, depending on the word but not the power. -/
def Slope (T : TowerFull m n 10 0 (i : ℕ∞)) (D : RankData m) (W : Wd m) (h : ℕ) : Prop :=
  ∃ C, ∀ j, score (current T D) (T.can i (prod W j)) ≤ j*h+C

theorem Recurs.rotate (h : Recurs T A) (q : ℕ) : Recurs T (A.rotate q) := by
  obtain ⟨L,R,g⟩ := h
  let t := q % A.length
  refine ⟨L++A.take t,A.drop t++R,fun j => ?_⟩
  specialize g (j+1)
  rw [List.rotate_eq_drop_append_take_mod]
  have e := Sec72.pow_split (A.take t) (A.drop t) j
  rw [List.take_append_drop] at e
  unfold prod at g ⊢
  rw [e] at g
  simpa only [t,List.append_assoc] using g

variable (sel : D.Rel = Selection.nextRel T i) (hn : 110 ≤ n)

include sel hn in
theorem peel (V W : Wd m) :
    ∃ C, ∀ Y, score (current T D) (T.can i Y) ≤ score (current T D) (T.can i (V++Y++W)) + C := by
  have pos : 1 ≤ n := by omega
  have h3 := Selection.next_ih3 (Vw T D) pos le_rfl (fun _ hj => setData_rel_of_le T D hj)
    ((setData_rel_succ T D).trans sel)
  let S := current T D
  have sum (X Y : Wd m) : score S (T.can i (X++Y)) ≤ score S (T.can i X)+score S (T.can i Y)+20 := by
    have h := product_bound (Vw T D) le_rfl h3 (score S) (mono _) (cut (rt_rot _ h3))
      (fun f => Pack10.right (rt_rot _ h3) f) X Y
    change score S ((setData T D).can i _) ≤ score S ((setData T D).can i _) +
      score S ((setData T D).can i _) + 20 at h
    rw [setData_can_of_le T D le_rfl] at h
    exact h
  refine ⟨score S (T.can i (invRev V)) + score S (T.can i (invRev W)) + 42,fun Y => ?_⟩
  have a := sum (invRev V) (V++Y++W)
  have b := sum (invRev V++(V++Y++W)) (invRev W)
  have same : T.can i (invRev V++(V++Y++W)++invRev W) = T.can i Y := by
    apply (T.toTower.cls_eq_iff le_rfl).mp
    simp only [T.toTower.cls_append,T.toTower.cls_invRev]
    group
  rw [same] at b
  change score S _ ≤ score S _ + _
  omega

namespace Frame

variable (w : Frame T D b H U Z k d)
include w

theorem copies (j : ℕ) (p : Protected (current T D) b H U Z P budget)
    (can : P++prod (U++Z++H) j++(U++Z++F) ∈ T.Can i) :
    score (current T D)
        (T.can i (P++prod (invRev (prod b n)++(U++Z++H)) j++(U++Z++F))) ≤
      budget + j*toll (current T D) Z d +
        (score (current T D) H + score (current T D) (U++Z++F) + 22) := by
  induction j generalizing P budget with
  | zero =>
    simp only [prod,List.replicate_zero,List.flatten_nil,List.append_nil,Nat.zero_mul,Nat.add_zero] at can ⊢
    rw [T.ih6 i le_rfl _ can]
    obtain ⟨_,L,J,rfl,hj,_,sc,_⟩ := p
    have z := mono (current T D) hj.isInfix
    have a := cut w.rot L J
    have b := cut w.rot (L++J) (U++Z++F)
    omega
  | succ j ih =>
    let E := prod (U++Z++H) j ++ (U++Z++F)
    have c : P++U++(Z++H++E) ∈ T.Can i := by
      simpa only [E,prod,List.replicate_succ,List.flatten_cons,List.append_assoc] using can
    obtain ⟨P',h,cls,g⟩ := w.step p c
    have obtained := ih g (by simpa only [E,List.append_assoc] using h)
    have e : T.can i (P++prod (invRev (prod b n)++(U++Z++H)) (j+1)++(U++Z++F)) =
        T.can i (P'++prod (invRev (prod b n)++(U++Z++H)) j++(U++Z++F)) := by
      apply (T.toTower.cls_eq_iff le_rfl).mp
      simp only [prod,List.replicate_succ,List.flatten_cons,T.toTower.cls_append,←cls,mul_assoc]
    rw [e,Nat.succ_mul]
    omega

theorem repeated (h : Recurs T (H++U++Z)) :
    Slope T D (invRev (prod b n)++(U++Z++H)) (toll (current T D) Z d) := by
  obtain ⟨L,R,g⟩ := h
  let P := L++(H++U++Z)++H
  have h0 := w.start L
  let a := score (current T D) (L++(H++U++Z))
  let b0 := score (current T D) H + score (current T D) (U++Z++R) + 22
  obtain ⟨c,peel'⟩ := peel w.sel (by have := w.lower;omega) P (U++Z++R)
  refine ⟨a+b0+c,fun j => ?_⟩
  have old : P++prod (U++Z++H) j++(U++Z++R) ∈ T.Can i := by
    specialize g (j+2)
    let A := H++U++Z
    have e : prod A (j+2) = A++(H++prod (U++Z++H) j++(U++Z)) := by
      change (List.replicate (j+1+1) A).flatten = _
      rw [List.replicate_succ,List.flatten_cons,prod,←Sec72.pow_split]
      simp only [A,List.append_assoc]
    change L++prod A (j+2)++R ∈ T.Can i at g
    rw [e] at g
    simpa only [A,P,List.append_assoc] using g
  have bound := w.copies j h0 (F:=R) old
  change score _ (T.can i (P++_++_)) ≤ a+_+b0 at bound
  exact (peel' _).trans (by omega)

theorem translated :
    Conj (relN (Vw T D).Rel (i+1)) (H++U++Z) (invRev (prod b n)++(U++Z++H)) := by
  have e : Conj (relN (Vw T D).Rel (i+1)) (H++U++Z) (U++Z++H) := by
    have r := conj_rot (N:=relN (Vw T D).Rel (i+1)) (H++(U++Z)) H.length
    rw [List.rotate_append_length_eq,← List.append_assoc H] at r
    exact r
  refine conj_trans e ?_
  simpa only [List.nil_append] using turn_conj (Vw T D) w.member
    (show []++prod b n=prod b n from rfl) (U++Z++H)

end Frame
end Burnside253.Repeat
end

-- Burnside253/RepeatShort
section
-- SPDX-License-Identifier: GPL-3.0-only
-- Short and wrapping cases adapted from Burnside253.Cycle and Wrap.


/-! Two inexpensive single replacements for the same cycle potential. -/
namespace Burnside253.Repeat
open BurnsideOdd BurnsideOdd.S72 BurnsideOdd.S72c Pack10
variable {m n i k d : ℕ} {R : ℕ∞} (T : Tower m n 10 0 R)

/-- Coarse bound for a full turn when there are at most 42 periods
to insert. The complementary subword costs at most d+11 after normalization.
The other subword costs at most its own score plus 30. -/
theorem coarse (h7 : T.H7) (h12 : T.H12 0) (hi : (i : ℕ∞) ≤ R)
    (hn : 110 ≤ n) (h3 : T.IH3At (i+1)) (ind : Independent T i)
    {A b Z : Wd m} {q : ℕ} (hk : k+d=n) (hd : 31 ≤ d) (gap : 91 + d < k)
    (hc : A ∈ T.Cycl i) (hb : b ∈ Rt T (i+1))
    (he : (List.replicate k b).flatten ++ Z = A.rotate q) :
    ∃ W, Conj (relN T.Rel (i+1)) (A.rotate q) W ∧
      score (Rt T (i+1)) (T.can i W) + 20 < score (Rt T (i+1)) (A.rotate q) := by
  let L := Rt T (i+1)
  let U := (List.replicate k b).flatten
  let V := FreeGroup.invRev (List.replicate d b).flatten
  have hrot := rt_rot T h3
  have e1 : k-10 ≤ score L U :=
    Pack10.full hrot hb (rt_prim T h3 _ hb) k
  obtain ⟨l,r,hA⟩ := cycl_witness T hc
  have hsq : A ++ A <:+: l ++ (List.replicate 10 A).flatten ++ r := by
    rw [← S41.pow_two]
    exact (S41.pow_prefix_pow A (by decide : 2 ≤ 10)).isInfix.trans ⟨l,r,rfl⟩
  have hsub : U ++ Z <:+: l ++ (List.replicate 10 A).flatten ++ r := by
    unfold U
    rw [he]
    exact (rotate_infix_sq A q).trans hsq
  have hV : V <:+: FreeGroup.invRev (l ++ (List.replicate 10 A).flatten ++ r) :=
    S41.infix_invRev ((S41.pow_prefix_pow b (by omega : d ≤ k)).isInfix.trans
      ((List.prefix_append U Z).isInfix.trans hsub))
  have hm : FreeGroup.invRev (l ++ (List.replicate 10 A).flatten ++ r) ∈ T.Can i := by
    have e := T.can_mem i hi (FreeGroup.invRev (l ++ (List.replicate 10 A).flatten ++ r))
    rw [h7 i hi, T.ih6 i hi _ hA] at e
    exact e


  have e3 : score L V ≤ d-9 := by
    unfold V
    rw [S41.invRev_pow]
    exact raw T h3 ind (rt_inv T h3 _ hb) ⟨d,List.infix_rfl⟩ (by rw [length_flatten_replicate])
  have e3' := subword T h7 h12 hi h3 hm hV
  have e4 := subword T h7 h12 hi h3 hA ((List.suffix_append U Z).isInfix.trans hsub)
  have e5 := product_bound T hi h3 (score L) (mono _) (cut hrot)
    (fun h => Pack10.right hrot h) V Z
  have e6 := Pack10.add L U Z
  rw [← he]
  refine ⟨V ++ Z, turn_conj T hb (V := (List.replicate d b).flatten)
    (by rw [← flatten_replicate_add, hk]) Z, ?_⟩
  change score L (T.can i (V ++ Z)) + 20 < score L (U ++ Z)
  unfold L at *; omega

/-- A cyclic occurrence straddling the entire rotation consumes
at most one extra reversed period; there is no remainder. -/
theorem wrap (h7 : T.H7) (h12 : T.H12 0) (hi : (i : ℕ∞) ≤ R)
    (hn : 110 ≤ n) (h3 : T.IH3At (i+1)) (ind : Independent T i)
    {A b : Wd m} {q : ℕ} (hk : k + d = n) (hd : 31 ≤ d) (gap : 42 + d < k)
    (hc : A ∈ T.Cycl i) (hb : b ∈ Rt T (i+1))
    (he : A.rotate q <+: (List.replicate n b).flatten)
    (hlo : (k-1)*b.length ≤ (A.rotate q).length)
    (live : FreeGroup.mk A ^ n ∉ relN T.Rel (i+1)) :
    ∃ W, Conj (relN T.Rel (i+1)) (A.rotate q) W ∧
      score (Rt T (i+1)) (T.can i W) + 20 < score (Rt T (i+1)) (A.rotate q) := by
  let L := Rt T (i+1)
  have pref : (List.replicate (k-1) b).flatten <+: A.rotate q :=
    List.prefix_of_prefix_length_le (S41.pow_prefix_pow b (by omega : k-1 ≤ n)) he
      (by rw [length_flatten_replicate]; exact hlo)
  -- Equality would put the whole rotated word in the cyclic subgroup
  -- generated by b. This contradicts survival of its nth power.
  have strict : (k-1)*b.length < (A.rotate q).length := by
    by_contra! short
    have eq := pref.eq_of_length (by rw [length_flatten_replicate];omega)
    apply live
    apply conj_pow_mem (conj_rot A q)
    rw [←eq]
    exact pow_mem_of_root le_rfl hb
  have hp := (rt_prim T h3 _ hb).length_pos
  have e1 : k-1-10 ≤ score L (A.rotate q) :=
    (Pack10.full (rt_rot T h3) hb (rt_prim T h3 _ hb) (k-1)).trans (Pack10.mono _ pref.isInfix)
  obtain ⟨V,hV⟩ := he
  have s : V <:+ (List.replicate (d+1) b).flatten := by
    have s1 : V <:+ (List.replicate n b).flatten := ⟨_, hV⟩
    have s2 : (List.replicate (d+1) b).flatten <:+ (List.replicate n b).flatten :=
      ⟨(List.replicate (k-1) b).flatten, by rw [← flatten_replicate_add, show k-1+(d+1)=n by omega]⟩
    have h := congrArg List.length hV
    rw [List.length_append, length_flatten_replicate] at h
    have hm : n*b.length = (k-1)*b.length + (d+1)*b.length := by
      rw [← Nat.add_mul, show k-1+(d+1)=n by omega]
    exact List.suffix_of_suffix_length_le s1 s2 (by rw [length_flatten_replicate]; omega)
  have hin := s.isInfix.trans (S41.pow_prefix_pow b (by omega : d+1 ≤ k-1)).isInfix
  have hv := S41.infix_invRev s.isInfix
  rw [S41.invRev_pow] at hv

  have vshort : (FreeGroup.invRev V).length < (d+1)*(FreeGroup.invRev b).length := by
    have sz := congrArg List.length hV
    rw [List.length_append,length_flatten_replicate] at sz
    have hm : n*b.length = (k-1)*b.length + (d+1)*b.length := by
      rw [← Nat.add_mul, show k-1+(d+1)=n by omega]
    rw [FreeGroup.invRev_length,FreeGroup.invRev_length]
    omega
  have e2 := raw_strict T h3 ind (rt_inv T h3 _ hb) ⟨d+1,hv⟩ vshort
  obtain ⟨l,r,hA⟩ := cycl_witness T hc
  have hsq : A ++ A <:+: l ++ (List.replicate 10 A).flatten ++ r := by
    rw [← S41.pow_two]
    exact (S41.pow_prefix_pow A (by decide : 2 ≤ 10)).isInfix.trans ⟨l,r,rfl⟩
  have hsub := S41.infix_invRev (hin.trans (pref.isInfix.trans ((rotate_infix_sq A q).trans hsq)))

  have e3 := subword T h7 h12 hi h3 (T.invRev_mem_can h7 hi hA) hsub
  refine ⟨FreeGroup.invRev V, ?_, ?_⟩
  · simpa only [List.append_nil] using turn_conj T hb hV []
  · change score L (T.can i (FreeGroup.invRev V)) + 20 < score L (A.rotate q)
    unfold L at *; omega

end Burnside253.Repeat
end

-- Burnside253/RepeatSlope
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! A least integer linear bound for the packing scores of powers.
The intercept is arbitrary, so fixed exterior words do not matter. -/
namespace Burnside253.Repeat
open BurnsideOdd BurnsideOdd.S72 BurnsideOdd.S72c BurnsideOdd.Ind
open FreeGroup (invRev)
open Pack10 Paths
variable {m n i : ℕ} {T : TowerFull m n 10 0 (i : ℕ∞)} {D : RankData m}
variable {a b A B E F H J L P Q R U V W X Y Z : Wd m}
variable {k d budget : ℕ}

variable (hn : 110 ≤ n) (sel : D.Rel = Selection.nextRel T i)

include hn sel in
theorem Slope.of_word (Y : Wd m) :
    Slope T D Y (score (current T D) ((Vw T D).can i Y) + 20) := by
  have h3 := Selection.next_ih3 (Vw T D) (by omega) le_rfl (fun _ hj => setData_rel_of_le T D hj)
    ((setData_rel_succ T D).trans sel)
  refine ⟨0,fun j => ?_⟩
  rw [Nat.add_zero,←setData_can_of_le T D le_rfl]
  exact power_bound (Vw T D) hn le_rfl h3 (score _) (mono _) (cut (rt_rot _ h3))
    (fun f => Pack10.right (rt_rot _ h3) f) (Pack10.add _) _ _

theorem Slope.period (h : Slope T D Y budget) {γ : ℕ}
    (shape : ∀ j, γ ≤ j → (Vw T D).can i (prod Y j) = L++prod A (j-γ)++R) (q : ℕ) :
    score (current T D) (A.rotate q) ≤ budget := by
  let E := score (current T D)
  have lo (j : ℕ) : j * E (A.rotate q) ≤ E (prod (A.rotate q) j) := by
    induction j with
    | zero => rw [Nat.zero_mul]; exact Nat.zero_le _
    | succ j ih =>
      have h := Pack10.add (current T D) (prod (A.rotate q) j) (A.rotate q)
      change E _ + E _ ≤ E _ at h
      rw [prod,Sec72.flatten_replicate_succ,Nat.succ_mul]
      exact (Nat.add_le_add_right ih _).trans h
  obtain ⟨C,g⟩ := h
  let j := (γ+1)*budget + C + 1
  have sub : prod (A.rotate q) j <:+: T.can i (prod Y (γ+1+j)) := by
    rw [←setData_can_of_le T D le_rfl]
    change _ <:+: (Vw T D).can i _
    rw [shape _ (by omega), show γ+1+j-γ=j+1 by omega]
    exact (rotation_infix A q j).trans (List.infix_append ..)
  have est : j * E (A.rotate q) ≤ (γ+1+j)*budget+C :=
    (lo j).trans ((mono _ sub).trans (g _))
  change E _ ≤ budget
  by_contra! bad
  have a := Nat.mul_le_mul_left j (show budget+1 ≤ E (A.rotate q) from bad)
  rw [Nat.add_mul (γ+1) j budget] at est
  rw [Nat.mul_succ] at a
  unfold j at *
  omega

/-- Minimize the integer slope among words in the required new
conjugacy class, then return to a period from the old IH 13. -/
theorem minimum (hn : 110 ≤ n) (sel : D.Rel = Selection.nextRel T i)
    (live : FreeGroup.mk X ^ n ∉ relN (Vw T D).Rel (i+1)) :
    ∃ A : Wd m, A ∈ (Vw T D).Cycl i ∧ Recurs T A ∧
      Conj (relN (Vw T D).Rel (i+1)) X A ∧
      ∀ q Y h, Conj (relN (Vw T D).Rel (i+1)) (A.rotate q) Y → Slope T D Y h →
        score (current T D) (A.rotate q) ≤ h := by
  classical
  let S := Vw T D
  let N := relN S.Rel (i+1)
  let P (k : ℕ) := ∃ Y : Wd m, Conj N X Y ∧ Slope T D Y k
  have ex : ∃ k, P k := ⟨_,X,conj_refl' X,Slope.of_word hn sel X⟩
  obtain ⟨Y,c,s⟩ := Nat.find_spec ex
  have y : FreeGroup.mk Y ^ n ∉ N := fun h => live (conj_pow_mem c h)
  have old : FreeGroup.mk Y ^ n ∉ relN S.Rel i :=
    fun h => y (S.N_mono (Nat.le_succ i) h)
  obtain ⟨j₀,M,W,Z,A,hj₀,hcan,ha⟩ := (setData T D).ih13 i le_rfl Y old
  have ya := conj_mono (S.N_mono (Nat.le_succ i)) (show Conj (relN S.Rel i) Y A from ha)
  have c' := conj_trans c ya
  have a : FreeGroup.mk A ^ n ∉ N := fun h => live (conj_pow_mem c' h)
  have cy := cycl_of_ihUpper S le_rfl hj₀ hcan (fun h => a (S.N_mono (Nat.le_succ i) h))
  let L := W ++ prod A (M-j₀)
  have shape : ∀ j, M ≤ j → S.can i (prod Y j) = L++prod A (j-M)++Z := by
    intro j hj
    change S.can i (List.replicate j Y).flatten = _
    rw [hcan j hj,show j-j₀=(M-j₀)+(j-M) by omega,flatten_replicate_add]
    simp only [L,prod,List.append_assoc]
  refine ⟨A,cy,⟨L,Z,?_⟩,c',fun q B h b e => ?_⟩
  · intro j
    have t := shape (j+M) (by omega)
    rw [Nat.add_sub_cancel] at t
    have u := S.can_mem i le_rfl (prod Y (j+M))
    rw [t] at u
    change _ ∈ (setData T D).Can i at u
    rwa [setData_Can_of_le T D le_rfl] at u
  · exact (s.period shape q).trans (Nat.find_min' ex (show P h from
      ⟨B,conj_trans (conj_trans c' (conj_rot A q)) b,e⟩))

end Burnside253.Repeat
end

-- Burnside253/RepeatDescent
section
-- SPDX-License-Identifier: GPL-3.0-only


/-!
Sharper cyclic descent.  The estimate uses a fixed ten-period
reserve and turns simultaneously in successive old periods.
The reserve credit yields k>d+42, permitting n≥187 with k=n-72.
No choice mechanism in the next rank is needed.
-/
namespace Burnside253.Repeat
open BurnsideOdd BurnsideOdd.S72 BurnsideOdd.S72c BurnsideOdd.Ind
open FreeGroup (invRev)
open Pack10 Paths
variable {m n i : ℕ} {T : TowerFull m n 10 0 (i : ℕ∞)} {D : RankData m}
variable {a b A B E F H J L P Q R U V W X Y Z : Wd m}
variable {k d budget : ℕ}

/-- Uniform cyclic bound on the old period representing X. -/
theorem descent (T : TowerFull m n 10 0 (i : ℕ∞)) (D : RankData m)
    (sel : D.Rel = Selection.nextRel T i)
    (hn : 176 ≤ n) (sum : k+d=n) (spare : 42 ≤ d) (gap : d+42 < k) :
    ShortPeriod (Vw T D) i k := by
  intro X live
  let S := Vw T D
  have small : 110 ≤ n := by omega
  have pos : 1 ≤ n := by omega
  have rel : S.Rel (i+1) = Selection.nextRel T i := (setData_rel_succ T D).trans sel
  have h3 := Selection.next_ih3 S pos le_rfl (fun _ hj => setData_rel_of_le T D hj) rel
  have h5 := root_independent pos sel
  obtain ⟨A,cy,again,c,low⟩ := minimum small sel live
  have a : FreeGroup.mk A ^ n ∉ relN S.Rel (i+1) := fun h => live (conj_pow_mem c h)
  have cheap (q : ℕ) (Y : Wd m) (g : Conj (relN S.Rel (i+1)) (A.rotate q) Y)
      (z : score (current T D) (S.can i Y)+20 < score (current T D) (A.rotate q)) :
      False :=
    z.not_ge (low q Y _ g (Slope.of_word small sel Y))
  have bound (j : ℕ) : Bounded S (i+1) (n-42) (prod A j) := by
    intro b W hb f sub
    by_contra! bad
    obtain ⟨q,b,hb,h⟩ := rotation_cases S h3 a hb f sub bad
    rcases h with ⟨Z,full⟩|⟨pref,len⟩
    · obtain ⟨Y,h,t⟩ := coarse S (setData T D).ih7 (setData T D).ih12 le_rfl
        small h3 h5 (d:=42) (by omega) (by decide) (by omega) cy hb full
      exact cheap _ _ h t
    · obtain ⟨Y,h,t⟩ := wrap S (setData T D).ih7 (setData T D).ih12 le_rfl
        small h3 h5 (d:=42) (by omega) (by decide) (by omega) cy hb (pref.trans (S41.pow_prefix_pow _ (by omega))) len a
      exact cheap _ _ h t
  refine ⟨A,cy,c,?_⟩
  intro j b W hb f sub
  by_contra! bad
  obtain ⟨q,b,hb,h⟩ := rotation_cases S h3 a hb f sub bad
  rcases h with ⟨Z,full⟩|⟨pref,len⟩
  · let H := prod b 10
    let U := prod b (k-10)
    have e : H++U++Z=A.rotate q := by
      unfold H U prod
      rw [←flatten_replicate_add,show 10+(k-10)=k by omega,full]
    have r : Selection.Root T i b := by
      change (List.replicate n b).flatten ∈ S.Rel (i+1) at hb
      rwa [rel,Selection.root_iff pos] at hb
    have aq : FreeGroup.mk (A.rotate q) ^ n ∉ relN S.Rel (i+1) :=
      fun h => a (conj_pow_mem (conj_rot A q) h)
    have proper : ¬ FracPower b (H++U++Z) := by
      rw [e]
      intro all
      obtain ⟨v,N,pre⟩ := S44b.frac_prefix_rot r.prim.length_pos all
      have cap := bound 2 b _ hb all (by rw [prod,S41.pow_two];exact rotate_infix_sq A q)
      have size := Nat.mul_le_mul_right b.length (show n-42 ≤ n by omega)
      have pref : A.rotate q <+: prod (b.rotate v) n :=
        S44b.prefix_pow_comparable pre (List.prefix_refl _)
          (by rw [length_flatten_replicate,List.length_rotate b v];exact cap.trans size)
      have len : (k-1)*(b.rotate v).length ≤ (A.rotate q).length := by
        rw [← full,List.length_append,length_flatten_replicate,List.length_rotate]
        exact (Nat.mul_le_mul_right b.length (Nat.sub_le k 1)).trans (Nat.le_add_right ..)
      obtain ⟨Y,h,t⟩ := wrap S (setData T D).ih7 (setData T D).ih12 le_rfl
        small h3 h5 sum (by omega) (by omega) cy (rt_rot S h3 _ hb v) pref len a
      exact cheap _ _ h t
    have w : Frame T D b H U Z k d := by
      refine ⟨hn,sel,r,sum,spare,gap,rfl,rfl,proper,by rwa [e],fun j => ?_⟩
      rw [e]
      exact bounded_infix (bound (j+1)) (rotation_infix A q j)
    have cy' := again.rotate q
    rw [←e] at cy'
    have upper := low q
    rw [←e] at upper
    exact w.cheap.not_ge (upper _ _ w.translated (w.repeated cy'))
  · obtain ⟨Y,h,t⟩ := wrap S (setData T D).ih7 (setData T D).ih12 le_rfl
      small h3 h5 sum (by omega) (by omega) cy hb (pref.trans (S41.pow_prefix_pow _ (by omega))) len a
    exact cheap _ _ h t

/-- The smallest integral bound furnished by the strict inequality k > (n-k)+42.
The statement concerns the old representative in a rank step. -/
theorem balanced (T : TowerFull m n 10 0 (i : ℕ∞)) (D : RankData m)
    (sel : D.Rel = Selection.nextRel T i) (hn : 176 ≤ n) :
    ShortPeriod (Vw T D) i ((n+44)/2) :=
  descent T D sel hn (d := n-(n+44)/2) (by omega) (by omega) (by omega)

theorem balanced_min (sum : k+d=n) (gap : d+42 < k) : (n+44)/2 ≤ k := by
  omega

theorem at191 (T : TowerFull m 191 10 0 (i : ℕ∞)) (D : RankData m)
    (sel : D.Rel = Selection.nextRel T i) : ShortPeriod (Vw T D) i 117 :=
  balanced T D sel (by decide)

theorem at193 (T : TowerFull m 193 10 0 (i : ℕ∞)) (D : RankData m)
    (sel : D.Rel = Selection.nextRel T i) : ShortPeriod (Vw T D) i 118 :=
  balanced T D sel (by decide)

#print axioms balanced
#print axioms balanced_min
#print axioms at191
#print axioms at193

theorem descent73 (T : TowerFull m n 10 0 (i : ℕ∞)) (D : RankData m)
    (sel : D.Rel = Selection.nextRel T i) (hn : 187 ≤ n) :
    ShortPeriod (Vw T D) i (n-72) :=
  descent T D sel (by omega) (d:=72) (by omega) (by decide) (by omega)

theorem descent71 (T : TowerFull m n 10 0 (i : ℕ∞)) (D : RankData m)
    (sel : D.Rel = Selection.nextRel T i) (hn : 185 ≤ n) :
    ShortPeriod (Vw T D) i (n-71) :=
  descent T D sel (by omega) (d:=71) (by omega) (by decide) (by omega)

/-- The first, coarser exclusion is uniform from 176 on. -/
theorem descent66 (T : TowerFull m n 10 0 (i : ℕ∞)) (D : RankData m)
    (sel : D.Rel = Selection.nextRel T i) (hn : 176 ≤ n) :
    ShortPeriod (Vw T D) i (n-66) :=
  descent T D sel hn (d:=66) (by omega) (by decide) (by omega)

#print axioms descent66
#print axioms descent73
#print axioms descent71
end Burnside253.Repeat
end
