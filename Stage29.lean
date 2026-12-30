module
public import CreditArms
public import Stage12
public import Stage27

@[expose] public section

-- Burnside253/FastLongGuard
section
-- SPDX-License-Identifier: GPL-3.0-only





namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Descending (Chain entry live site next silent)
open Burnside253.Step (withRoots)
open Square (Span Bar)
variable {m n k N i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {p : ℕ → ℕ} {O : Config m} {A : Chain}
    {g : Cube T (withRoots T) hn N p O}

theorem Records.full_prior (h : Records g A) (mix : PairMix T) (lb : 188 ≤ n) (ix : Index (nextRoots T hn) N p O)
    (fixed : Incoming.ZeroTest A n) (hi : On N i) :
    (O.s i).width ≤ ((g.v (Function.update zero i true)).s i).width + 12*p i ∨
    PriorSmall (nextRoots T hn) O.w (p i) (O.s i).start := by
  have v := h.force_valid
  have li := h.isOn.mpr hi
  obtain ⟨a,b,best⟩ := v.best li
  have act (d) : Incoming.Usable A n i d false := by
    have use := v.actual i d
    rwa [Incoming.zero_iff.mpr fixed] at use
  have lo := (v.pay_rectangle li (act false) (act true) best).2.1 true
  have l : i-1 ≠ i := by have := hi.1;omega
  have htrue := h.length_at li (Function.update zero i true)
  simp only [Sweep.len,site,↓reduceIte,Function.update_self, Function.update_of_ne l, Function.update_of_ne
    (show i+1 ≠ i by omega)] at htrue
  change (entry A i).F false true false = _ at htrue
  have width : (entry A i).F false false false = ((O.s i).width:ℤ) := by
    rw [← g.start];exact h.length_at li zero
  rw [Incoming.zero_iff.mpr fixed] at lo
  simp only [zero] at lo
  have left := best.left
  have right := best.right
  cases a
  · have cheap := v.pay_cheap li (act true) (.inr right) false false
    have no := Incoming.pay_band A i true false false false
    have yes := Incoming.pay_band A i true false true false
    have per : (Incoming.paySite A i true).p = p i := h.period _ li
    simp only [per] at cheap
    simp only [site,↓reduceIte,Bool.not_false,Bool.not_true,h.period _ li] at no yes
    left;omega
  rw [Incoming.zero_iff.mpr fixed] at left
  obtain ⟨hj,le⟩ := h.allow_small li false left
  exact .inr (h.prior_of_allow ix h.force_valid mix lb hi hj le left)

end Burnside253.Paths.Track

namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Descending (Chain entry live site next silent)
open Burnside253.Step (withRoots)
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k i j q p : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {A B L P Q Z R X W D E K a b U V H M Y G C S : Wd m} {I J : Span}

def Support (T : TowerFull m n 10 0 (k : ℕ∞)) (q : ℕ) (P U : Wd m) : Prop :=
  (∃ A x, A ∈ Decided.fixedWords T ∧ P++x <+: A ∧ x <+: U ∧ 6*q ≤ x.length) ∨
  (∃ A, A ∈ Decided.fixedWords T ∧ P <+: A) ∧
  ∀ {hn : 1 ≤ n} {L Z b Y : Wd m}, P=L++Z → Fits (nextRoots T hn).set 20 Z →
    Selection.Root T k b → b.length < q → Y <:+ L → FracPower b Y →
    93*b.length ≤ Y.length → Locked T hn L b.length Y.length

def Anchor (T : TowerFull m n 10 0 (k : ℕ∞)) (a P U Q : Wd m) : Prop :=
  Support T a.length P U

def SupportsArc (T : TowerFull m n 10 0 (k : ℕ∞)) (q : ℕ) (P U Z D G : Wd m) : Prop :=
  ∀ {A x}, A ∈ Decided.fixedWords T → P++x <+: A → x <+: U → 6*q ≤ x.length →
    ∀ {H b}, H <+: G → Selection.Root T k b → FracPower b H → 11*b.length < 2*H.length →
      b.length < q → ∃ R, A=P++R ∧ Bridge213 T q Z R D H

theorem supportsArc [Splice6 T] (lb : 191 ≤ n) (rt : Selection.Root T k a) (per : a.length = q)
    (word : P++U++Q ∈ T.Can k) (large : 10*a.length ≤ U.length)
    (cl : oldClass T Z * oldClass T C = oldClass T D)
    (eq : U++invRev (C++G++E) = (List.replicate n a).flatten)
    (ex : L++D++G++S ∈ T.Can k) (len : 11*a.length ≤ G.length) :
    SupportsArc T q P U Z D G := by
  subst q
  intro A x fixed px xu big H b sub rb fb long small
  obtain ⟨R,eqA⟩ := px
  rw [List.append_assoc] at eqA
  have old := (TailChart.fixed_strip (by omega) fixed).1
  rw [←eqA] at old
  exact ⟨x++R,eqA.symm,arc209 lb rt old word large cl (List.prefix_append _ _)
    xu big eq ex len sub rb fb long small⟩

private theorem bar_small [Burnside253.Paths.Hub.Stable T] (mix : Mix T) (lb : 191 ≤ n)
    (fixed : A ∈ Decided.fixedWords T) (old : Bar (nextRoots T hn) A p I) :
    2*I.width ≤ (n+28)*p := by
  have f := (TailChart.fixed_strip38 mix (by omega) fixed).2
  rw [← nextRoots_eq T (withRoots T) hn rfl] at f
  obtain ⟨_,x,cx,rfl,rx⟩ := old
  simpa only [Span.stop,Nat.add_sub_cancel_left] using Marks.reading_fit f cx rx.toReads

private theorem fixed_price [Burnside253.Paths.Hub.Stable T] (mix : Mix T) (lb : 191 ≤ n)
    (fixed : A ∈ Decided.fixedWords T)
    (old : Bar (nextRoots T hn) A p I) (wide : I.start+52*p ≤ L.length)
    (last : L.length ≤ I.stop) {w : ℕ} (cap : w ≤ L.length-I.start+21*p)
    (high : n*p<w+72*p)
    (guard : 2*(L.length-I.start)+31*p<2*w →
      (L.length-I.start+16*p<w ∨ w+71*p≤n*p) →
      ¬RecoveredZero T A L I.start p (2*(w-(L.length-I.start)-11*p))) :
    LongPay T hn A p I.start w := by
  have bound := bar_small mix lb fixed old
  obtain ⟨C,c⟩ := ChartOf.of_fixed fixed
  have fix := c.membership.mp fixed
  obtain @⟨N,r,O,one,_,g,ix,h,_⟩ := c
  obtain ⟨j,hj,eqJ,hp⟩ := Pin.locate ix g.pin_start old (by unfold Span.stop at last;omega)
  have loss := h.full_loss fix hj
  have prior := h.full_prior mix (by omega) ix fix hj
  have side := (g.next hj (x:=zero) rfl).side
  rw [g.start] at side
  rw [←hp,←eqJ] at side loss prior
  exact long_credit_side (e:=w+72*p-n*p) mix lb side last bound (by omega) cap (by omega)
    (by omega) (.inr ⟨loss,prior,guard⟩)

private theorem long_pay_change {w : ℕ} (a : L <+: A) (b : L <+: X)
    (old : Bar (nextRoots T hn) A p I) (current : Bar (nextRoots T hn) X p J)
    (eq : I.start=J.start) (wide : J.start+11*p ≤ L.length)
    (pay : LongPay T hn A p I.start w) : LongPay T hn X p J.start w := by
  obtain ⟨upper,small,cost⟩ := pay
  refine ⟨upper,small.transfer old current eq wide a b,?_⟩
  rw [eq] at cost
  apply FirstCredit.change cost
  obtain ⟨Y,hY⟩ := b
  obtain ⟨M,hM⟩ := a
  rw [←hY,←hM,List.take_append_of_le_length wide,List.take_append_of_le_length wide]

private theorem locked_start {d : ℕ} (a : L <+: A) (b : L <+: X)
    (old : Bar (nextRoots T hn) A p I) (current : Bar (nextRoots T hn) X p J)
    (size : J.start+d=L.length) (short : I.start+d≤L.length)
    (last : L.length ≤ I.stop) (large : 52*p ≤ d) : I.start = J.start := by
  have pos := current.pos
  have same : SamePrefix A X L.length := by
    obtain ⟨Y,rfl⟩ := a
    obtain ⟨M,rfl⟩ := b
    intro t ht
    rw [List.getElem?_append_left ht,List.getElem?_append_left ht]
  obtain ⟨_,x,_,px,rx⟩ := old
  obtain ⟨⟨len,_⟩,y,_,py,ry⟩ := current
  have reach := (rx.toReads.restrict le_rfl (by omega) last).copy same le_rfl b.length_le
  have eq := eq_of_one (reach.common ry.toReads (l:=J.start) (r:=J.start+p)
    (by omega) le_rfl (by omega) (by unfold Span.stop;omega)) (px.trans py.symm) (by omega)
  subst x
  have := (ry.contains reach (by unfold Span.stop;omega) (by omega)).1
  omega

/-- A fixed prefix transfers its price to a longer reading. Only a
gain greater than fifteen and a half periods requires a bridge. -/
theorem prefix_long_pay [Burnside253.Paths.Hub.Stable T] (mix : Mix T) (lb : 191 ≤ n)
    (ha : A ∈ Decided.fixedWords T) (pre : L <+: A)
    (sub : L <+: X) (current : Bar (nextRoots T hn) X p J)
    (low : J.start+52*p ≤ L.length) (endp : L.length ≤ J.stop)
    (cap : J.width ≤ L.length-J.start+21*p)
    (big : n*p < J.width+72*p)
    (guard : 2*(L.length-J.start)+31*p<2*J.width →
      (L.length-J.start+16*p<J.width ∨ J.width+71*p≤n*p) →
      ¬RecoveredZero T A L J.start p (2*(J.width-(L.length-J.start)-11*p))) :
    LongPay T hn X p J.start J.width := by
  unfold Span.stop at endp
  have same : SamePrefix X A L.length := by
    obtain ⟨Y,rfl⟩ := sub
    obtain ⟨M,rfl⟩ := pre
    intro t ht
    rw [List.getElem?_append_left ht,List.getElem?_append_left ht]
  have newBar := current
  obtain ⟨_,t,ct,pt,rx⟩ := current
  have rd := (rx.toReads.restrict (a:=J.start) (b:=L.length) le_rfl (by omega)
    (by unfold Span.stop;omega)).copy same le_rfl pre.length_le
  obtain ⟨stop,le,old⟩ := extend_right rd (by
    intro t ht
    rw [← same t (by omega)]
    exact rx.left t ht)
  let I : Span := ⟨J.start,stop-J.start⟩
  have oldBar : Bar (nextRoots T hn) A p I := by
    refine Bar.of_long (by change 11*p ≤ stop-J.start;omega) ct pt ?_
    change Run A t J.start (J.start+(stop-J.start))
    rwa [Nat.add_sub_of_le (by omega)]
  apply long_pay_change pre sub oldBar newBar rfl (by omega)
  apply fixed_price (L:=L) mix lb ha oldBar (by change J.start+52*p ≤ _;omega)
    (by change _ ≤ J.start+(stop-J.start);omega)
    (by change J.width ≤ L.length-J.start+21*p;omega) big
  exact guard

theorem flank_paid [Burnside253.Paths.Hub.Stable T] (mix : Mix T) (lb : 191 ≤ n)
    (anchor : Anchor T a P U Q) (eqP : P=L++Z) (fit : Fits (nextRoots T hn).set 20 Z)
    (arc : SupportsArc T a.length P U Z D G)
    (sub : L <+: X) (current : Bar (nextRoots T hn) X b.length J)
    (rt : Selection.Root T k b) (lt : 2*b.length ≤ H.length → b.length < a.length)
    (fy : FracPower b (Y++D++H)) (sy : Y <:+ L) (pg : H <+: G)
    (low : J.start+Y.length=L.length) (length : J.width=Y.length+D.length+H.length)
    (size : D.length ≤ 10*b.length) (tail : H.length ≤ 11*b.length)
    (big : n*b.length < J.width+72*b.length) :
    LongPay T hn X b.length J.start J.width := by
  have num := Nat.mul_le_mul_right b.length lb
  have pos := rt.prim.length_pos
  have first := Sec72.fracPower_infix fy (List.infix_append_left.trans List.infix_append_left)
  rcases anchor with ⟨A,x,ha,px,xu,bx⟩|⟨⟨A₀,ha₀,pre₀⟩,pr⟩
  · have pre : L <+: A := (show L <+: P from ⟨Z,eqP.symm⟩).trans ((List.prefix_append _ _).trans px)
    apply prefix_long_pay mix lb ha pre sub current (by omega)
      (by unfold Span.stop;omega) (by omega) big
    intro deep _ recovered
    have lt := lt (by omega)
    obtain ⟨R,e,tr⟩ := arc ha px xu bx pg rt
      (Sec72.fracPower_infix fy List.infix_append_right) (by omega) lt
    rw [eqP] at e
    obtain ⟨F,hF⟩ := sy
    have len := congrArg List.length hF
    rw [List.length_append] at len
    exact recovered.reject_zero tr e hn rt rfl lt hF.symm (by change F.length=J.start;omega)
      fy (by omega) (.inl (by change 22*b.length+2*(J.width-(L.length-J.start)-11*b.length) ≤ _;omega))
      (by omega)
  by_cases enough : 2*b.length ≤ H.length
  swap
  · have pre : L <+: A₀ := (show L <+: P from ⟨Z,eqP.symm⟩).trans pre₀
    exact prefix_long_pay mix lb ha₀ pre sub current (by omega)
      (by unfold Span.stop;omega) (by omega) big (by intro deep;omega)
  obtain ⟨A,I,K,V,pre,hA,old,side,short,last,price,prior⟩ :=
    pr eqP fit rt (lt enough) sy first (by omega)
  have start := locked_start pre sub old current low short last (by omega)
  apply long_pay_change pre sub old current start (by omega)
  have bound := bar_small mix lb hA old
  exact long_credit_side (e:=J.width+72*b.length-n*b.length) (s:=L.length-I.start)
    mix lb side last bound (by omega) (by omega) (by omega) (by omega) (.inl ⟨price,prior⟩)

end Burnside253.Paths.WindowTurn
end

-- Burnside253/FastSparse
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! A long dense reading spends at most three of its periods
in each free shoulder and in the part between the two shoulders. -/
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k q : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {P Q a b U V W L R D E : Wd m}

private theorem inside_piece {s t : ℕ} (l : P.length ≤ s) (h : t ≤ P.length+U.length) :
    Transport.part (P++U++Q) s t <:+: U := by
  by_cases lo : s ≤ t
  swap
  · rw [Transport.part,Nat.sub_eq_zero_of_le (by omega),List.take_zero]
    exact List.nil_prefix.isInfix
  have eq : Transport.part (P++U++Q) P.length (P.length+U.length) = U := by
    rw [Transport.part,Nat.add_sub_cancel_left,List.append_assoc,List.drop_left,List.take_left]
  rw [Transport.part,Transport.phase_eq _ l
      (show s+(t-s) ≤ P.length+U.length by omega),eq]
  exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix

private theorem common_piece (eq : L++W++R = P++U++Q) :
    ∃ S, S <:+: U ∧ S <:+: W ∧ S.length =
      min (P.length+U.length) (L.length+W.length) - max P.length L.length := by
  let l := max P.length L.length
  let t := min (P.length+U.length) (L.length+W.length)
  refine ⟨Transport.part (P++U++Q) l t,
    inside_piece (le_max_left ..) (min_le_left ..),?_,Transport.size ?_⟩
  · rw [←eq]
    exact inside_piece (le_max_right ..) (min_le_right ..)
  · rw [List.length_append,List.length_append]
    unfold t;omega

private theorem sparse_side (hn : 1 ≤ n) (rt : Selection.Root T k a) (dense : Dense T a)
    (eq : L++D++R = P++U++Q) (fu : FracPower a U) (fd : Fits (nextRoots T hn).set 20 D) :
    2*(min (P.length+U.length) (L.length+D.length) - max P.length L.length) ≤ 5*a.length := by
  obtain ⟨S,sub,inside,len⟩ := common_piece eq
  rw [←len]
  exact dense.short hn rt (Sec72.fracPower_infix fu sub) (fd.infix inside)

private theorem sparse_same (hn : 1 ≤ n) (rt : Selection.Root T k a)
    (eq : L++W++R = P++U++Q) (fu : FracPower a U)
    (occ : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P U Q)
    (long : 127*a.length ≤ U.length)
    (hb : Selection.Root T k b) (same : b.length=a.length) (fb : FracPower b W)
    (fw : Fits (nextRoots T hn).set 22 W)
    (guard : OneGuard (nextRoots T hn) L W a.length ∧
      OneGuard (nextRoots T hn) (invRev R) (invRev W) a.length) :
    min (P.length+U.length) (L.length+W.length) - max P.length L.length ≤ 3*a.length := by
  by_contra! high
  obtain ⟨x,_,px,run⟩ := run_of_maxOcc (nextRoots_ctx T (withRoots T) hn rfl)
    occ ((at_root (D:=withRoots T) rfl hn).mpr rt) fu
  obtain ⟨j,see⟩ := (frac_iff hb.prim L W R).mp fb
  rw [eq] at see
  have mt := run.toReads.common see (l:=max P.length L.length)
    (r:=min (P.length+U.length) (L.length+W.length))
    (le_max_left ..) (le_max_right ..) (min_le_left ..) (min_le_right ..)
  have line := eq_of_one mt (show x.p = b.length from px.trans same.symm) (by omega)
  rw [←line] at see
  obtain ⟨lo,hi⟩ := run.contains see (by omega) (by omega)
  have pre : P <+: L++W++R := ⟨U++Q,by rw [eq,List.append_assoc]⟩
  obtain ⟨A,pa⟩ := List.prefix_of_prefix_length_le pre
    (show L <+: L++W++R from ⟨W++R,by rw [List.append_assoc]⟩) lo
  have size := congrArg List.length eq
  simp only [List.length_append] at size
  have suf : Q <:+ L++W++R := ⟨P++U,eq.symm⟩
  obtain ⟨B,bq⟩ := List.suffix_of_suffix_length_le suf (List.suffix_append _ R) (by omega)
  have mid : A++W++B = U := by
    rw [←pa,←bq] at eq
    apply List.append_cancel_left (as:=P)
    apply List.append_cancel_right (bs:=Q)
    simpa only [List.append_assoc] using eq
  have left : A.length < 10*a.length := by
    apply guard.1 (by omega) a rt rfl A ⟨P,pa⟩
    apply Sec72.fracPower_infix fu
    rw [←mid];exact List.infix_append_left
  have right : (invRev B).length < 10*a.length := by
    apply guard.2 (by rw [FreeGroup.invRev_length];omega) (invRev a) (rt.inverse le_rfl)
      FreeGroup.invRev_length (invRev B) (S71d.invRev_suffix_of_prefix (show B <+: R from ⟨Q,bq⟩))
    apply Sec72.fracPower_infix (fracPower_invRev fu)
    rw [←mid,FreeGroup.invRev_append,FreeGroup.invRev_append,←List.append_assoc]
    exact List.infix_append_left
  have width := fw _ hb W (List.infix_refl _) fb
  rw [FreeGroup.invRev_length] at right
  rw [←mid,List.length_append,List.length_append] at long
  omega

theorem sparse (hn : 1 ≤ n) (rt : Selection.Root T k a) (dense : Dense T a)
    (eq : L++D++W++E++R = P++U++Q) (fu : FracPower a U)
    (occ : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P U Q)
    (long : 127*a.length ≤ U.length) (fd : Fits (nextRoots T hn).set 20 D)
    (fe : Fits (nextRoots T hn).set 20 E)
    (word : ∃ b ∈ (nextRoots T hn).set, b.length=q ∧ FracPower b W)
    (fw : Fits (nextRoots T hn).set 22 W)
    (guard : OneGuard (nextRoots T hn) (L++D) W q ∧
      OneGuard (nextRoots T hn) (invRev R++invRev E) (invRev W) q) :
    min (P.length+U.length) (L.length+(D++W++E).length) - max P.length L.length ≤ 8*a.length := by
  have left := sparse_side (L:=L) (R:=W++E++R) hn rt dense
    (by simpa only [List.append_assoc] using eq) fu fd
  have right := sparse_side hn rt dense eq fu fe
  have mid : L++D++W++(E++R) = P++U++Q := by simpa only [List.append_assoc] using eq
  have gap : min (P.length+U.length) ((L++D).length+W.length) -
      max P.length (L++D).length ≤ 3*a.length := by
    obtain ⟨b,hb,per,fb⟩ := word
    by_cases same : b.length=a.length
    · apply sparse_same hn rt mid fu occ long hb same fb fw
      rw [FreeGroup.invRev_append,←same,per]
      exact guard
    obtain ⟨S,sub,inside,len⟩ := common_piece mid
    rw [←len]
    exact dense.other hn rt (Sec72.fracPower_infix fu sub) hb (Sec72.fracPower_infix fb inside) same
  simp only [List.length_append] at right gap ⊢
  omega

theorem sparse_pair6 (hn : 1 ≤ n) (rt : Selection.Root T k a) (dense : Dense T a)
    (eq : L++D++E++R = P++U++Q) (fu : FracPower a U)
    (fd : Fits (nextRoots T hn).set 20 D) (fe : Fits (nextRoots T hn).set 20 E) :
    min (P.length+U.length) (L.length+(D++E).length) - max P.length L.length ≤ 6*a.length := by
  have left := sparse_side (L:=L) (R:=E++R) hn rt dense
    (by simpa only [List.append_assoc] using eq) fu fd
  have right := sparse_side hn rt dense eq fu fe
  simp only [List.length_append] at right ⊢
  omega

theorem sparse_pair (hn : 1 ≤ n) (rt : Selection.Root T k a) (dense : Dense T a)
    (eq : L++D++E++R = P++U++Q) (fu : FracPower a U)
    (_occ : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P U Q)
    (_long : 127*a.length ≤ U.length)
    (fd : Fits (nextRoots T hn).set 20 D) (fe : Fits (nextRoots T hn).set 20 E) :
    min (P.length+U.length) (L.length+(D++E).length) - max P.length L.length ≤ 8*a.length := by
  have := sparse_pair6 hn rt dense eq fu fd fe
  omega

end Burnside253.Paths.WindowTurn
end

-- Burnside253/FastBind
section
-- SPDX-License-Identifier: GPL-3.0-only


namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k i j q p : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {A B L P Q Z R X W D E J K a b U V H M Y G C S : Wd m} {I I' : Span}

def Sparse (T : TowerFull m n 10 0 (k : ℕ∞)) (L E R : Wd m) : Prop :=
  ∀ {a P U Q}, Selection.Root T k a → Dense T a → L++E++R = P++U++Q →
    FracPower a U → ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P U Q →
    127*a.length ≤ U.length →
    min (P.length+U.length) (L.length+E.length) - max P.length L.length ≤ 8*a.length

def Front209 (T : TowerFull m n 10 0 (k : ℕ∞)) (A L E : Wd m) : Prop :=
  ∀ {P D}, P <+: A → P++D=L++E → L.length ≤ P.length →
    Fits (roots (withRoots T) n) 20 D ∨ Protected T P

def Half211 (T : TowerFull m n 10 0 (k : ℕ∞)) (A B X : Wd m) : Prop :=
  ∃ L E R, X = L++E++R ∧ L <+: A ∧ L.length < A.length ∧ R <:+ B ∧ R.length < B.length ∧
    Sparse T L E R ∧ Front209 T A L E ∧ Fits (roots (withRoots T) n) 62 E ∧
    CreditFit T (L++E)

def Renew211 (T : TowerFull m n 10 0 (k : ℕ∞)) (A B X : Wd m) : Prop :=
  ∃ L E R, X = L++E++R ∧ L <+: A ∧ L.length < A.length ∧ R <:+ B ∧ R.length < B.length ∧
    Sparse T L E R ∧
    (Fits (roots (withRoots T) n) 20 E ∨ Protected T L) ∧
    (Fits (roots (withRoots T) n) 20 E ∨ Protected T (invRev R)) ∧ Fits (roots (withRoots T) n) 62 E ∧
    CreditFit T (L++E) ∧
    CreditFit T (invRev (E++R))

end Burnside253.Paths.WindowTurn
end

-- Burnside253/FastShield
section
-- SPDX-License-Identifier: GPL-3.0-only




/-! A retained prefix protects shorter readings even when the next
periodic turn starts fewer than six periods before the seam. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Descending (Chain entry live site next silent)
open Burnside253.Step (withRoots)
open Square (Span Bar)
variable {m n k t N i j q : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {p : ℕ → ℕ} {O : Config m} {A : Chain}
    {g : Cube T (withRoots T) hn N p O} {L Z R : Wd m} {I : Span}

private theorem later_guard {X Y : Wd m} {r : ℕ} {J J' : Span}
    (ed : Square.Side T (withRoots T) r X Y J J')
    (bar : Bar (nextRoots T hn) X q I) (ord : I.start < J.start)
    (wide : 24*q ≤ I.width) :
    SamePrefix X Y (I.start+3*q) ∧ I.start+3*q ≤ Y.length := by
  have next := (ed.bars rfl hn).1
  have space : I.start+13*q ≤ J.start := by
    have large := (bar.contact next ord).1
    unfold Span.contact Span.stop at large
    omega
  obtain ⟨U,V,W,a,S,X',G,Y',ready,corr,_,rfl,rfl,st,_,wd,_⟩ := ed
  obtain ⟨y,z,l,c,e,_,change,_⟩ := ready.left_change rfl corr
  obtain ⟨_,x,cx,rfl,read⟩ := bar
  rw [st] at space
  have bound : I.start+3*x.p ≤ l := by
    by_contra! lt
    have short := change.oldSide.bound cx
      (read.restrict (a:=I.start+3*x.p) (b:=I.start+13*x.p)
        (by omega) (by omega) (by unfold Span.stop;omega)) lt.le space
    omega
  exact ⟨fun t h => change.same t (h.trans_le bound),
    bound.trans (change.newCut.trans (change.newRead.order.trans change.newRead.bound))⟩

private theorem later_column (h : Records g A) (hi : On N i) (hj : On N (i+1))
    (before : (O.s i).start < L.length) (after : L.length ≤ (O.s i).stop)
    (same : SamePrefix O.w (g.v (Function.update zero (i+1) true)).w L.length)
    (fit : L.length ≤ (g.v (Function.update zero (i+1) true)).w.length) :
    ((L.length-(O.s i).start : ℕ) : ℤ) ≤ (entry A i).F false false true := by
  have li := h.isOn.mpr hi
  have tab := h.length_at li (Function.update zero (i+1) true)
  simp only [Sweep.len,site,↓reduceIte,Function.update_self,Function.update_of_ne
    (show i-1 ≠ i+1 by omega),Function.update_of_ne (show i ≠ i+1 by omega)] at tab
  change (entry A i).F false false true = _ at tab
  rw [tab]
  have step := g.next (x:=zero) hj rfl
  rw [g.start] at step
  have start := (step.left i hi (by omega)).same
  obtain ⟨_,x,_,px,prev⟩ := g.pin_start.bar _ hi
  obtain ⟨⟨big,_⟩,y,_,py,now⟩ := (g.valid (Function.update zero (i+1) true)).bar _ hi
  have read := (prev.toReads.restrict le_rfl before.le after).copy same le_rfl fit
  by_cases enough : L.length ≤ (O.s i).start + 10*p i
  · omega
  have eq := eq_of_one (read.common now.toReads (l:=(O.s i).start)
    (r:=(O.s i).start+p i) le_rfl start.ge (by omega) (by unfold Span.stop;omega))
    (px.trans py.symm) (by omega)
  subst y
  have := x.pos
  have := now.contains read (by unfold Span.stop;omega) (by omega)
  unfold Span.stop at this
  omega

private theorem later_bound (mix : PairMix T) (lb : 188 ≤ n) (ix : Index (nextRoots T hn) N p O) (h : Records g A) (fixed : Incoming.ZeroTest A n)
    (hi : On N i)
    (before : (O.s i).start < L.length) (after : L.length ≤ (O.s i).stop)
    (floor : 92*p i ≤ L.length-(O.s i).start)
    (near : On N (i+1) → p (i+1) ≤ p i →
      SamePrefix O.w (g.v (Function.update zero (i+1) true)).w L.length ∧
      L.length ≤ (g.v (Function.update zero (i+1) true)).w.length) :
    let z := ((g.v (Function.update zero i true)).s i).width
    L.length-(O.s i).start ≤ z+12*p i ∧
    (L.length-(O.s i).start ≤ z ∨ PriorSmall (nextRoots T hn) O.w (p i) (O.s i).start) := by
  have v := h.force_valid
  have li := h.isOn.mpr hi
  have pos : 0 < (entry A i).p := (v.table _ li true).pos
  obtain ⟨a,b,best⟩ := v.best li
  have old : (entry A i).F false false false = ((O.s i).width:ℤ) := by
    rw [← g.start];exact h.length_at li zero
  have col : ((L.length-(O.s i).start : ℕ) : ℤ) ≤ (entry A i).F false false b := by
    cases b
    · unfold Span.stop at after;omega
    have right := best.right
    rw [Incoming.zero_iff.mpr fixed] at right
    obtain ⟨on,le⟩ := h.allow_small li true right
    obtain ⟨same,fit⟩ := near on le
    exact later_column h hi on before after same fit
  have l : i-1 ≠ i := by have := hi.1;omega
  have htrue := h.length_at li (Function.update zero i true)
  simp only [Sweep.len,site,↓reduceIte,Function.update_self, Function.update_of_ne l, Function.update_of_ne
    (show i+1 ≠ i by omega)] at htrue
  change (entry A i).F false true false = _ at htrue
  have price := h.column_price fixed hi best col (by unfold Span.stop at after;omega)
  refine ⟨by omega,?_⟩
  cases a
  · have := price.2 rfl
    left;omega
  have left := best.left
  rw [Incoming.zero_iff.mpr fixed] at left
  obtain ⟨hj,le⟩ := h.allow_small li false left
  exact .inr (h.prior_of_allow ix h.force_valid mix lb hi hj le left)

variable {P X U W a b H C D Y : Wd m}

private theorem outside_bar {r : ℕ} {J K : Span}
    (old : Bar (nextRoots T hn) X (p i) J)
    (next : Bar (nextRoots T hn) X r K)
    (bar : Bar (nextRoots T hn) X q I)
    (less : J.start < K.start) (early : K.start < I.start)
    (size : Square.Rich (nextRoots T hn) X r K)
    (strong : Marked (nextRoots T hn) X r K 50 ∨ J.contact K < 2*r)
    (eqL : X=P++Z++a++W) (eqR : X=U++D++C)
    (fz : Fits (nextRoots T hn).set 20 Z) (fd : Fits (nextRoots T hn).set 20 D)
    (rt : Selection.Root T k b) (fa : FracPower b a) (pr : r < b.length)
    (endp : P.length ≤ J.stop) (st : I.start=U.length+D.length)
    (bound : U.length ≤ (P++Z++a).length) : False := by
  obtain ⟨y,cy,py,rd,u,lo,hi,clean,extra⟩ : ∃ y,
      (nextRoots T hn).family.current y ∧ y.p=r ∧ Run X y K.start K.stop ∧
      ∃ u, K.start ≤ u ∧ u+45*y.p ≤ K.stop ∧ y.clean u ∧
      (u+50*y.p ≤ K.stop ∨ J.contact K < 2*r) := by
    rcases strong with tag|low
    · obtain ⟨y,cy,py,rd,u,lo,hi,clean⟩ := tag
      exact ⟨y,cy,py,rd,u,lo,by omega,clean,.inl (by omega)⟩
    obtain ⟨y,cy,py,rd,u,lo,hi,clean⟩ := size
    exact ⟨y,cy,py,rd,u,lo,by omega,clean,.inr low⟩
  have guard : Marks.Good (nextRoots T hn).family X ⟨y,K.start,K.stop⟩ :=
    ⟨cy,rd,u,lo,hi,clean⟩
  have ls := old.order next less
  have rs := next.order bar early
  obtain ⟨_,v,cv,_,rv⟩ := old
  obtain ⟨_,w,cw,_,rw⟩ := bar
  have le := guard.before cv rv less ls lo clean
  have ge := guard.after cw rw early rs hi clean
  dsimp only at le ge
  have left := inside fz cy (P:=P) (Q:=a++W) (by
    rw [←List.append_assoc _ a W,←eqL];exact rd.toReads)
  have right := inside fd cy (P:=U) (Q:=C) (by rw [←eqR];exact rd.toReads)
  obtain ⟨t,h⟩ := (frac_iff rt.prim (P++Z) a W).mp fa
  rw [←eqL] at h
  let z := lineOf b rt.prim t
  have cz : (nextRoots T hn).family.current z := ⟨_,rt,t,rfl⟩
  have mt : Match y z (max K.start (P++Z).length)
      (min K.stop ((P++Z).length+a.length) - max K.start (P++Z).length) :=
    rd.common h (le_max_left ..) (le_max_right ..) (min_le_left ..) (min_le_right ..)
  have pz : z.p=b.length := rfl
  have ne : y ≠ z := by intro e;rw [e] at py;omega
  -- The central ten periods start at the same clean phase as the marker.
  -- The two fitted pieces consume at most ten periods on either side.
  have := y.pos
  simp only [List.length_append] at mt bound
  rcases extra with full|low
  · have high : u+40*y.p < I.start := by
      by_contra! bad
      have h := rd.common rw.toReads (l:=I.start) (r:=K.stop) early.le le_rfl le_rfl rs.le
      exact h.no_clean_right cy cw (rd.distinct rw early rs (by omega))
        (by omega) (by omega) ((y.clean_mul u 50).mpr clean)
    have cut := (y.clean_mul u 20).mpr clean
    unfold Span.stop at mt left right endp hi le full
    apply mt.no_clean_left cy cz ne (r:=u+20*y.p) _ _ cut <;> omega
  have cut := (y.clean_mul u 15).mpr clean
  unfold Span.contact at low
  unfold Span.stop at mt left right endp hi le low
  apply mt.no_clean_left cy cz ne (r:=u+15*y.p) _ _ cut <;> omega

theorem protected_of_bar [Burnside253.Paths.Hub.Stable T] (_mix : Mix T) (_lb : 191 ≤ n) (hx : X ∈ Decided.fixedWords T)
    (e : X=U++D++C) (fd : Fits (nextRoots T hn).set 20 D)
    (bar : Bar (nextRoots T hn) X q I) (wide : 24*q ≤ I.width)
    (st : I.start = U.length+D.length)
    (pre : L <+: X) (low : U.length ≤ L.length) (up : L.length ≤ I.start+21*q)
    (echo : Echo T X L I.start) : Protected T L := by
  intro hn' a x Z P b Y rt fx eq fz hb small sy fy
  have pos := hb.prim.length_pos
  intro enough
  obtain ⟨W,hW⟩ := pre
  obtain ⟨F,hF⟩ := sy
  obtain ⟨t,rd⟩ := (frac_iff hb.prim F Y (Z++x++W)).mp fy
  have whole : X=P++Z++x++W := by rw [←eq,hW]
  have val : F++Y++(Z++x++W) = X := by rw [hF,whole];simp only [List.append_assoc]
  rw [val] at rd
  have cy : (nextRoots T hn).family.current (lineOf b hb.prim t) := ⟨_,hb,t,rfl⟩
  obtain ⟨u,⟨hit,per,start,stop⟩,_⟩ := Marks.extend cy rd
    (by change F.length+52*b.length ≤ _;omega)
  obtain ⟨N,p,O,A,g,ix,rfl,h,_,front,fix⟩ := front_fixed hn' hx
  obtain ⟨i,hi,sp,tp,hp⟩ := ix.locate51 hit (by rw [per];change u.start+51*b.length ≤ _;omega)
  rw [per] at hp
  change p i=b.length at hp
  have gen := g.pin_start.bar _ hi
  have len := congrArg List.length hF
  rw [List.length_append] at len
  have last : P.length ≤ (O.s i).stop := by omega
  have first : (O.s i).start < I.start := by
    by_contra! wrong
    have high := (List.prefix_append _ x).trans (show P++Z++x <+: O.w from ⟨W,whole.symm⟩)
    have le : P.length ≤ L.length := by rw [eq];simp
    rcases wrong.eq_or_lt with eq|lt
    · have := (bar.inject gen eq).2
      omega
    have := (bar.contact gen lt).2
    unfold Span.contact Span.stop at this
    omega
  have advance := gen.smaller_contact bar first
  unfold Span.contact at advance
  let V := P.take (P.length-b.length)
  have vlen : V.length = P.length-b.length := by simp [V]
  have bound := later_bound (L:=V) _mix (by omega) ix h fix hi (by omega) (by omega) (by omega)
  have side := (g.next (x:=zero) hi rfl).side
  rw [g.start] at side
  have sub : P <+: O.w := ⟨Z++x++W,by simp only [whole,List.append_assoc]⟩
  rw [←hp]
  refine ⟨_,_,_,_,sub,hx,gen,side,by omega,last,?_⟩
  suffices gap : On N (i+1) → p (i+1) ≤ p i →
      SamePrefix O.w (g.v (Function.update zero (i+1) true)).w V.length ∧
      V.length ≤ (g.v (Function.update zero (i+1) true)).w.length by
    obtain ⟨u,gap'⟩ := bound gap
    exact ⟨by omega,gap'.imp_left (fun l => by omega)⟩
  intro hj cheap
  rcases lt_trichotomy I.start (O.s (i+1)).start with lt|same|gt
  · have step := (g.next (x:=zero) hj rfl).side
    rw [g.start] at step
    obtain ⟨a,b⟩ := later_guard step bar lt wide
    exact ⟨fun t h => a _ (by omega),by omega⟩
  · have step := (g.next (x:=zero) hj rfl).side
    rw [g.start] at step
    obtain ⟨W',v⟩ := echo step same.symm
    have le : V.length ≤ L.length := by rw [eq];simp;omega
    refine ⟨?_,by rw [←v,List.length_append];omega⟩
    intro t ht
    rw [←hW,←v,List.getElem?_append_left (by omega : t<L.length),
      List.getElem?_append_left (by omega : t<L.length)]
  exfalso
  exact outside_bar gen (g.pin_start.bar _ hj) bar (ix.strict hi hj (by omega)).1 gt
    (ix.rich45 hj) (((front ((O.s (i+1)).stop+1)).light _ hj (Nat.lt_succ_self _)).imp_right
      (fun a => a _ _ gen (ix.rich45 hi) (ix.strict hi hj (by omega)).1)) whole e fz fd rt fx (by omega) last st (by rwa [←eq])

end Burnside253.Paths.Track
end

-- Burnside253/FastHalf
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Combine unequal decompositions of the same word, using the
prefix from the right estimate and the suffix from the left.
If these meet, the new middle can be empty. -/
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {A B L P Q R X D E U V : Wd m}

private theorem reverse_half_fit {q : ℕ} (hn : 1 ≤ n)
    (fit : Fits (roots (withRoots T) n) q X) :
    Fits (roots (withRoots T) n) q (invRev X) := by
  rw [←nextRoots_eq T (withRoots T) hn rfl] at fit ⊢
  intro b hb W sub fr
  have hh := fit _ (hb.inverse le_rfl) _ (by
    have := infix_invRev sub
    simpa only [FreeGroup.invRev_invRev] using this) (fracPower_invRev fr)
  simpa only [FreeGroup.invRev_length] using hh

private theorem front_trim209 (h : Front209 T A L E)
    (la : P <+: A) (e : X = L++E++R) (e' : X = P++D++Q)
    (lp : L.length ≤ P.length) (rq : R.length ≤ Q.length) :
    Fits (roots (withRoots T) n) 20 D ∨ Protected T P := by
  have size := congrArg List.length (e.symm.trans e')
  simp only [List.length_append] at size
  have sub := List.prefix_of_prefix_length_le (show P++D <+: X from ⟨Q,e'.symm⟩)
    (show L++E <+: X from ⟨R,e.symm⟩) (by rw [List.length_append,List.length_append];omega)
  obtain ⟨H,eh⟩ := sub
  rw [List.append_assoc] at eh
  exact (h la eh lp).imp_left (fun f => f.infix List.infix_append_left)

private theorem prefix_larger209 (la : L <+: A) (pa : P <+: A)
    (lt : L.length < A.length) (pt : P.length < A.length)
    (lx : L <+: X) (px : P <+: X) :
    ∃ G, G <+: A ∧ G.length < A.length ∧ G <+: X ∧
      L.length ≤ G.length ∧ P.length ≤ G.length := by
  rcases le_total L.length P.length with h|h
  · exact ⟨P,pa,pt,px,h,le_rfl⟩
  exact ⟨L,la,lt,lx,le_rfl,h⟩

private theorem suffix_rev209 (h : invRev R <+: invRev X) : R <:+ X := by
  obtain ⟨D,hd⟩ := h
  have z := congrArg invRev hd
  rw [FreeGroup.invRev_append,FreeGroup.invRev_invRev,FreeGroup.invRev_invRev] at z
  exact ⟨_,z⟩

theorem Half211.combine (h : Half211 T A B X) (lb : 191 ≤ n)
    (rev : Half211 T (invRev B) (invRev A) (invRev X))
    (fitB : Fits (roots (withRoots T) n) (n+(n-144)) B) : Renew211 T A B X := by
  have hn : 1 ≤ n := by omega
  obtain ⟨L,E,R,eq,la,strict,rb,short,sp,front,middle,left⟩ := h
  obtain ⟨Y,F,Z,ey,yb,yt,za,small,_,back,_,fr⟩ := rev
  have lx : L <+: X := ⟨E++R,by rw [eq,List.append_assoc]⟩
  have rx : R <:+ X := ⟨_,eq.symm⟩
  have pa := prefix_invRev_of_suffix za
  have px := prefix_invRev_of_suffix (show Z <:+ invRev X from ⟨_,ey.symm⟩)
  rw [FreeGroup.invRev_invRev] at pa px
  have pt : (invRev Z).length < A.length := by
    rw [FreeGroup.invRev_length] at small ⊢;exact small
  obtain ⟨P,pa,pt,px,lp,zp⟩ := prefix_larger209 la pa strict pt lx px
  have rt : (invRev R).length < (invRev B).length := by
    rw [FreeGroup.invRev_length,FreeGroup.invRev_length];exact short
  obtain ⟨J,jb,jt,jx,rj,yj⟩ := prefix_larger209 (prefix_invRev_of_suffix rb) yb rt yt
    (prefix_invRev_of_suffix rx) (show Y <+: invRev X from ⟨F++Z,by rw [ey,List.append_assoc]⟩)
  let Q := invRev J
  have qe : invRev Q = J := FreeGroup.invRev_invRev
  have qb : Q <:+ B := suffix_rev209 (by rw [qe];exact jb)
  have qx : Q <:+ X := suffix_rev209 (by rw [qe];exact jx)
  have qt : Q.length < B.length := by
    unfold Q;rw [FreeGroup.invRev_length] at jt ⊢;exact jt
  have rq : R.length ≤ Q.length := by
    unfold Q;rw [FreeGroup.invRev_length] at rj ⊢;exact rj
  have s := congrArg List.length eq
  have t := congrArg List.length ey
  simp only [List.length_append,FreeGroup.invRev_length] at s t zp
  by_cases meet : X.length ≤ P.length + Q.length
  · let i := min P.length (L++E).length
    have up : i ≤ X.length := (min_le_left ..).trans px.length_le
    have len : (X.take i).length = i := by rw [List.length_take,min_eq_left up]
    have take : X.take i <+: P := List.prefix_of_prefix_length_le (List.take_prefix _ _) px
      (by rw [len];exact min_le_left ..)
    have drop : X.drop i <:+ Q := List.suffix_of_suffix_length_le (List.drop_suffix _ _) qx
      (by rw [List.length_drop];unfold i;rw [List.length_append];omega)
    have pre : X.take i <+: L++E := List.prefix_of_prefix_length_le (List.take_prefix _ _)
      (show L++E <+: X from ⟨_,eq.symm⟩) (by rw [len];exact min_le_right ..)
    have nil := middle.infix (show ([] : Wd m) <:+: E from List.nil_prefix.isInfix)
    have nil20 : Fits (roots (withRoots T) n) 20 ([] : Wd m) := by
      intro b hb M sub f;have z := sub.length_le;rw [List.length_nil] at z;omega
    refine ⟨X.take i,[],X.drop i,by rw [List.append_nil,List.take_append_drop],take.trans pa,
      take.length_le.trans_lt pt,drop.trans qb,drop.length_le.trans_lt qt,?_,
      .inl nil20,.inl nil20,nil,?_,?_⟩
    · intro a F U G ha dense e fu occ large
      rw [List.length_nil];omega
    · rw [List.append_nil];exact left.trim (by omega) pre
    · rw [List.nil_append];exact credit_of_fits (by omega) (reverse_half_fit hn (fitB.infix (drop.trans qb).isInfix))
  obtain ⟨W,wp⟩ := px
  have wlen := congrArg List.length wp
  rw [List.length_append] at wlen
  obtain ⟨D,hd⟩ := List.suffix_of_suffix_length_le qx (show W <:+ X from ⟨P,wp⟩) (by omega)
  have word : X=P++D++Q := by rw [List.append_assoc,hd,wp]
  have revword : invRev X=invRev Q++invRev D++invRev P := by
    rw [word,FreeGroup.invRev_append,FreeGroup.invRev_append,List.append_assoc]
  have d := congrArg List.length word
  simp only [List.length_append] at d
  have le : P++D <+: L++E := List.prefix_of_prefix_length_le
    (show P++D <+: X from ⟨Q,word.symm⟩) (show L++E <+: X from ⟨_,eq.symm⟩)
    (by rw [List.length_append,List.length_append];omega)
  have ri : invRev Q++invRev D <+: Y++F := List.prefix_of_prefix_length_le
    (show invRev Q++invRev D <+: invRev X from ⟨_,revword.symm⟩)
    (show Y++F <+: invRev X from ⟨_,ey.symm⟩)
    (by simp only [List.length_append,FreeGroup.invRev_length];omega)
  refine ⟨P,D,Q,word,pa,pt,qb,qt,?_,front_trim209 front pa eq word lp rq,?_,?_,
    left.trim (by omega) le,?_⟩
  · intro a F U G ha dense e fu occ large
    have bound := sp ha dense (eq.symm.trans (word.trans e)) fu occ large
    omega
  · have g := front_trim209 back (prefix_invRev_of_suffix qb) ey revword
      (by rw [qe];exact yj) (by rw [FreeGroup.invRev_length];omega)
    exact g.imp_left (fun f => by simpa only [FreeGroup.invRev_invRev] using reverse_half_fit hn f)
  · obtain ⟨H,eh⟩ := le
    have len := congrArg List.length eh
    simp only [List.length_append] at len
    have sub : D++H <:+ E := List.suffix_of_suffix_length_le
      (show D++H <:+ L++E from ⟨P,by rw [←List.append_assoc,eh]⟩)
      (List.suffix_append _ _) (by rw [List.length_append];omega)
    exact middle.infix (List.infix_append_left.trans sub.isInfix)
  · rw [FreeGroup.invRev_append];exact fr.trim (by omega) ri

end Burnside253.Paths.WindowTurn
end
