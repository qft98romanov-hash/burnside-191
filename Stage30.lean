module
public import EarlyCredit
public import Stage26

@[expose] public section

-- Burnside253/NarrowStrong
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! The first turn of the old product gives a stronger alternative.
Unless both opposed readings are long, a single turn suffices. Its
left loss consists of two free pieces and one periodic fragment.
Two translates of one gate then protect the required prefix. -/
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
open Decided (fixedWords)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {one : 1 ≤ n}
    {a b c X Y Z L E R A B P U Q D V W : Wd m}

def OpposedStrong (T : TowerFull m n 10 0 (k : ℕ∞)) (a : Wd m) : Prop :=
  ∃ c X Y, Selection.Root T k c ∧ FracPower c X ∧ FracPower c Y ∧
    FracPower a X ∧ FracPower a (invRev Y) ∧
    40*c.length < X.length ∧ 40*c.length < Y.length ∧
    150*c.length < X.length+Y.length

theorem Opposed.phase (opp : Opposed T a) (j : ℕ) : Opposed T (a.rotate j) := by
  obtain ⟨c,X,Y,hc,gx,gy,fx,fy,rest⟩ := opp
  obtain ⟨t,e⟩ := List.IsRotated.symm (show List.IsRotated a (a.rotate j) from ⟨j,rfl⟩)
  exact ⟨c,X,Y,hc,gx,gy,S44b.frac_of_rotate t (by rw [e];exact fx),
    S44b.frac_of_rotate t (by rw [e];exact fy),rest⟩

theorem Opposed.no_cycle (opp : Opposed T a) (hn : 1 ≤ n) (ha : NewFree T a)
    (old : Z ∈ T.Can k) (sub : ten a <:+: Z)
    (hb : Selection.Root T k b) (fr : FracPower a W) (run : FracPower b W) : W.length < a.length := by
  by_contra! bad
  obtain ⟨j,pre⟩ := S44.rot_pow_prefix (k:=1) ha.1.length_pos fr (by omega)
  rw [S41.pow_one] at pre
  obtain ⟨root,Y,mem,lit⟩ := ha.phase_old hn old sub j
  exact (opp.phase j).impossible_line hn root mem lit hb (Sec72.fracPower_infix run pre.isInfix)

private theorem amount_turned (lb : 191 ≤ n)
    (fl : Fits (roots (withRoots T) n) (n+27) L)
    (fr : Fits (roots (withRoots T) n) (n+27) R)
    (fe : Fits (roots (withRoots T) n) 20 E)
    (hc : Selection.Root T k c) (e : L++E++R=P++U++Q)
    (la : P <+: L) (rb : Q <:+ R) (fu : FracPower c U)
    (front : ∀ ⦃c⦄, c ∈ roots (withRoots T) n → ∀ ⦃X⦄, X <:+ L →
      FracPower c X → FracPower a X)
    (back : ∀ ⦃c⦄, c ∈ roots (withRoots T) n → ∀ ⦃X⦄, X <+: R →
      FracPower c X → FracPower a (invRev X))
    (none : ¬OpposedStrong T a) :
    U.length+31*c.length ≤ n*c.length+2 ∧
      ∃ X, L=P++X ∧ FracPower c X ∧ FracPower a X := by
  obtain ⟨X,rfl⟩ := la
  obtain ⟨Y,rfl⟩ := rb
  have eq : X++E++Y = U := by
    apply List.append_cancel_right (bs:=Q)
    apply List.append_cancel_left (as:=P)
    simpa only [List.append_assoc] using e
  rw [←eq] at fu ⊢
  have hit := (Selection.root_iff (by omega : 1 ≤ n)).mpr hc
  have fx := Sec72.fracPower_infix fu (List.infix_append_left.trans List.infix_append_left)
  have fy := Sec72.fracPower_infix fu List.infix_append_right
  have mid := Sec72.fracPower_infix fu (List.infix_append_right.trans List.infix_append_left)
  have x := front hit (List.suffix_append _ _) fx
  have y := back hit (List.prefix_append _ _) fy
  refine ⟨?_,X,rfl,fx,x⟩
  have l := fl c hit X List.infix_append_right fx
  have r := fr c hit Y List.infix_append_left fy
  have d := fe c hit E (List.infix_refl _) mid
  have min := Nat.mul_le_mul_right c.length lb
  rw [Nat.add_mul] at l r
  rw [List.length_append,List.length_append]
  by_contra! high
  exact none ⟨c,X,Y,hc,fx,fy,x,y,by omega,by omega,by omega⟩

set_option maxHeartbeats 1800000 in
theorem one_turn_only [Stable T] [ForkActive T] [Splice6 T] (mix : Mix T)
    (lb : 191 ≤ n) (odd : n%2=1)
    (ha : A ∈ fixedWords T) (hb : B ∈ fixedWords T)
    (la : L <+: A) (rb : R <:+ B) (free : FreeMod n T.Rel 10 k E)
    (can : L++E++R ∈ T.Can k)
    (front : ∀ ⦃c⦄, c ∈ roots (withRoots T) n → ∀ ⦃X⦄, X <:+ L →
      FracPower c X → FracPower a X)
    (back : ∀ ⦃c⦄, c ∈ roots (withRoots T) n → ∀ ⦃X⦄, X <+: R →
      FracPower c X → FracPower a (invRev X))
    (opp : Opposed T a) (none : ¬OpposedStrong T a) :
    ∃ M P D X c, Flexible T (by omega) M ∧
      (setData T (withRoots T)).toTower.cls (k+1) M =
        (setData T (withRoots T)).toTower.cls (k+1) (L++E++R) ∧
      P <+: M ∧ L=P++D++X ∧ Sec72.Free (nextRoots T (by omega)).set 10 D ∧
      Selection.Root T k c ∧ FracPower c X ∧ FracPower a X := by
  have pos : 1 ≤ n := by omega
  by_cases band : Flexible T pos (L++E++R)
  · obtain ⟨c,_,_,hc,_⟩ := opp
    have empty : Sec72.Free (nextRoots T pos).set 10 [] := by
      intro a ha bad
      have := ((nextRoots T pos).primitive _ ha).length_pos
      have ll := bad.length_le
      rw [length_flatten_replicate,List.length_nil] at ll
      omega
    refine ⟨_,L,[],[],c,band,rfl,?_,by simp,empty,hc,?_,?_⟩
    · exact (List.prefix_append _ _).trans (List.prefix_append _ _)
    · exact ⟨0,by simp⟩
    · exact ⟨0,by simp⟩
  have l := (TailChart.fixed_strip35 mix (by omega) odd ha).2.infix la.isInfix
  have r := (TailChart.fixed_strip35 mix (by omega) odd hb).2.infix rb.isInfix
  have mid : Fits (roots (withRoots T) n) 20 E := by
    rw [← nextRoots_eq T (withRoots T) pos rfl]
    have f : Sec72.Free (nextRoots T pos).set 10 E :=
      fun b h => free.2 b h.prim (fun j _ hj => h.fresh j hj)
    intro b h W sub fr
    have := Sec72.Free.bnd (nextRoots T pos).rotate h f W sub fr
    omega
  have sparse : Sparse T L E R := by
    intro a P U Q rt dense eq fu occ long
    rw [←nextRoots_eq T (withRoots T) pos rfl] at mid
    have h := sparse_pair pos rt dense (D:=[]) (E:=E) (L:=L) (R:=R)
      (by simpa using eq) fu occ long (mid.infix List.nil_prefix.isInfix) mid
    simpa using h
  have le : CreditFit T (L++E) := credit_of_fits (T:=T) (by omega) ((l.append mid).mono (by omega))
  have er : CreditFit T (invRev (E++R)) := by
    apply credit_of_fits (by omega)
    have z := (mid.append r).mono (show (20+(n+27)) ≤ n+(n-144) by omega)
    rw [← nextRoots_eq T (withRoots T) pos rfl] at z ⊢
    exact next_inv_fit T pos z
  obtain ⟨P,U,Q,c,e,pl,lp,qr,lq,root,fu,hm,over,lp',lq',excess⟩ :=
    crossing_credit mix lb ha hb la rb can le er band
  obtain ⟨bound,X,ex,fx,ax⟩ := amount_turned lb l r mid root e pl qr fu front back none
  obtain ⟨j,N,pre⟩ := S44b.frac_prefix_rot root.prim.length_pos fu
  have rt := root.rotate pos le_rfl j
  have long : n*(c.rotate j).length ≤ U.length+72*(c.rotate j).length := by
    rw [List.length_rotate]
    rw [Nat.sub_mul] at over
    omega
  have room : U.length+31*(c.rotate j).length ≤ n*(c.rotate j).length+2 := by
    rwa [List.length_rotate]
  have sel : (withRoots T).Rel = Selection.nextRel T k := rfl
  obtain ⟨aa,bb⟩ := build_anchor lb ha hb la rb l r e pl qr rt pre hm long (by rwa [List.length_rotate]) sparse (.inl mid) (.inl mid)
  have upper : U.length ≤ n*(c.rotate j).length+75*(c.rotate j).length := by
    have := rt.prim.length_pos
    omega
  obtain ⟨V,M,hv,hx,old,cls,goal⟩ := safe_prepare mix lb sel rt (e ▸ can) hm aa bb pre long
    upper (l.infix pl.isInfix) (r.infix qr.isInfix)
  have flex := goal.resolve_right (fun h => by have := h.1;omega)
  have eq : U++invRev V = (List.replicate n (c.rotate j)).flatten := by
    rcases hv with h|h
    · exact h
    rw [h,List.length_append,length_flatten_replicate] at room
    have := rt.prim.length_pos
    omega
  have lower : 10*(c.rotate j).length ≤ U.length := by
    have := Nat.mul_le_mul_right (c.rotate j).length lb
    omega
  have ready : Ready T (withRoots T) P U Q (c.rotate j) (invRev V) :=
    ⟨e ▸ can,rt,hm,eq,lower,room⟩
  obtain ⟨Y,G,Z,_,P',d₁,d₂,d₃,W,e₁,e₂,e₃,Q',A',B',cut,_⟩ := ready.exists_corresponding sel
  have res := cut.hres
  change (setData T (withRoots T)).can k _ = _ at res
  rw [setData_can_of_le T (withRoots T) le_rfl,FreeGroup.invRev_invRev,hx] at res
  refine ⟨M,P',d₁,X,c,flex,by rw [e];exact cls,?_,?_,?_,root,fx,ax⟩
  · rw [res]
    simp only [List.append_assoc]
    exact List.prefix_append _ _
  · rw [ex,cut.hL]
  rw [nextRoots_ctx T (withRoots T) pos rfl]
  exact (selected_axioms pos (D:=withRoots T) rfl).side_runs d₁ ⟨_,_,_,cut.triD,.inl rfl⟩

end Burnside253.Paths.WindowTurn

namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Track WindowTurn
open Burnside253.Step (withRoots)
open Decided (fixedWords)
open Descending (Chain entry live)
open Square (Span)
open FreeGroup (invRev)
variable {m n k N i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {O : Config m} {p : ℕ → ℕ}
    {X Y Z a b P Q U V F G H K J I L W D : Wd m}
    {A : Chain} {g : Cube T (withRoots T) hn N p O}

private theorem short_free [Stable T] [Splice6 T] (lb : 191 ≤ n)
    (ha : NewFree T a) (fixed : Z ∈ fixedWords T) (sub : ten a <:+: Z)
    (thick : ¬QuietPowers T a 36)
    (word : F++V=P++U) (fr : FracPower a V) (long : a.length ≤ V.length)
    (free : Sec72.Free (nextRoots T hn).set 10 U) : U.length < a.length := by
  by_contra! bad
  let W := V.drop (V.length-a.length)
  have ws : W <:+ F++V := (List.drop_suffix (V.length-a.length) V).trans (List.suffix_append _ _)
  have size : W.length=a.length := by unfold W;rw [List.length_drop];omega
  obtain ⟨j,pre⟩ := S44.rot_pow_prefix (k:=1) ha.1.length_pos
    (Sec72.fracPower_infix fr (List.drop_suffix (V.length-a.length) V).isInfix)
    (by change 1*a.length ≤ W.length;omega)
  rw [S41.pow_one] at pre
  obtain ⟨b,hb,hit⟩ := dense_visible lb ha fixed sub thick j
  have us := List.suffix_of_suffix_length_le ws (show U <:+ F++V from ⟨P,word.symm⟩) (by omega)
  exact free _ hb (hit.trans (pre.isInfix.trans us.isInfix))

private theorem carry_slice {u d : ℕ}
    (word : D = P++U++X) (free : Sec72.Free (nextRoots T hn).set 10 U)
    (hb : Selection.Root T k b)
    (gate : (D.drop u).take (ten b).length=ten b)
    (past : P.length ≤ u) (size : (ten b).length=d) : P.length+U.length < u+d := by
  by_contra! bad
  have lt : (u-P.length)+d ≤ U.length := by omega
  rw [List.append_assoc] at word
  rw [word,show u=P.length+(u-P.length) by omega,List.drop_length_add_append] at gate
  rw [List.drop_append_of_le_length (by omega),List.take_append_of_le_length (by rw [List.length_drop];omega)] at gate
  apply free _ hb
  change ten b <:+: U
  rw [←gate]
  exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix

private theorem carry_pair {s : ℕ}
    (word : D = F++(List.replicate 13 a).flatten++G)
    (cut : D = P++U++X++Y)
    (small : X.length < a.length)
    (free : Sec72.Free (nextRoots T hn).set 10 U)
    (free' : Sec72.Free (nextRoots T hn).set 10 Y)
    {c : Wd m} (hb : Selection.Root T k b) (hc : Selection.Root T k c)
    (sub : L++ten b++ten c <+: P)
    (st : L.length=s) (lo : F.length ≤ s) (eq : b.length = c.length)
    (hi : s+20*b.length ≤ F.length+8*a.length) :
    s+4*a.length ≤ P.length := by
  by_contra! short
  have piece : L++ten b++ten c <+: D := sub.trans
    (show P <+: _ from ⟨U++X++Y,by simp only [List.append_assoc,cut]⟩)
  have eq₁ : (D.drop s).take (ten b).length = ten b := by
    obtain ⟨R,r⟩ := piece
    rw [←r,←st,List.append_assoc,List.append_assoc,List.drop_left,List.take_left]
  have eq₂ : (D.drop (s+(ten b).length)).take (ten c).length = ten c := by
    obtain ⟨R,r⟩ := piece
    rw [←r,←st,←List.length_append,List.append_assoc,List.drop_left,List.take_left]
  have len : (ten b).length=10*b.length := length_flatten_replicate _ _
  have len' : (ten c).length=10*b.length := by rw [ten,length_flatten_replicate,eq]
  have one (x d : ℕ) (l : F.length ≤ x) (h : x+d ≤ F.length+12*a.length) :
      (D.drop x).take d = (D.drop (x+a.length)).take d := by
    have u := block_window (z:=x-F.length) (d:=d) word (by omega)
    rwa [←Nat.add_assoc,Nat.add_sub_of_le l] at u
  have move₁ := eq₁
  iterate 4 rw [one _ _ (by omega) (by omega)] at move₁
  have move₂ := eq₂
  iterate 5 rw [one _ _ (by omega) (by omega)] at move₂
  have next := carry_slice (show D=P++U++(X++Y) from by rw [cut,List.append_assoc])
    free hb move₁ (by omega) len
  have last := carry_slice (show D=P++U++X++Y++[] from by rw [List.append_nil];exact cut)
    free' hc move₂ (by simp only [List.length_append];omega) len'
  rw [List.length_append,List.length_append] at last
  have lenD := congrArg List.length (word.symm.trans cut)
  simp only [List.length_append,length_flatten_replicate] at lenD
  omega

set_option maxHeartbeats 2000000 in
private theorem gate_turned [Stable T] [Splice6 T] (lb : 191 ≤ n)
    (ha : NewFree T a) (fixed : Z ∈ fixedWords T) (sub : ten a <:+: Z)
    (mem : X ∈ fixedWords T) (ix : Index (nextRoots T hn) N p O) (h : Records g A)
    (front : ∀ d, Forward ix d) (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (po : P <+: O.w) (px : P <+: X)
    (word : F++V = F++(List.replicate 13 a).flatten++G)
    (cut : F++V = P++U++H++Y)
    (small : H.length < a.length)
    (free : Sec72.Free (nextRoots T hn).set 10 U)
    (free' : Sec72.Free (nextRoots T hn).set 10 Y)
    (fr : FracPower a V) (hb : Selection.Root T k b) (lit : ten b <:+: a)
    (plen : F.length+10*a.length ≤ P.length) :
    ReachesLeft (g.v (Incoming.solve A n)).w X (F++(List.replicate 7 a).flatten) := by
  let E := F++(List.replicate 7 a).flatten
  have el : E.length=F.length+7*a.length := by unfold E; rw [List.length_append,length_flatten_replicate]
  have pa := ha.1.length_pos
  have line : P <+: F++V := ⟨U++H++Y,by simp only [cut,List.append_assoc]⟩
  have big : F++ten a <+: P := by
    have dec : F++V=F++ten a++((List.replicate 3 a).flatten++G) := by
      rw [word,show 13=10+3 by decide,flatten_replicate_add]
      simp only [ten,List.append_assoc]
    exact List.prefix_of_prefix_length_le (show F++ten a <+: F++V from ⟨_,dec.symm⟩)
      line (by rw [List.length_append,ten,length_flatten_replicate];omega)
  obtain ⟨Q,q⟩ := big.trans po
  obtain ⟨R,r⟩ := big.trans px
  let x := Incoming.solve A n
  by_cases turned : ∃ i, On N i ∧ x i = true
  swap
  · have same : g.v x = g.v zero := by
      apply g.agree
      intro j hj
      cases bit : x j
      · rfl
      exact (turned ⟨j,hj,bit⟩).elim
    exact ⟨P,by rw [show Incoming.solve A n=x from rfl,same,g.start];exact po,px,by
      rw [List.length_append,length_flatten_replicate];omega⟩
  obtain ⟨i,hi,bit,before⟩ := first_turn turned
  have ex : O.w=F++(List.replicate 10 a).flatten++Q := q.symm
  have st : F.length+5*a.length < (O.s i).start := by
    let B := F++(List.replicate 4 a).flatten
    have ex' : O.w=B++(List.replicate 6 a).flatten++Q := by
      unfold B
      rw [ex,show 10=4+6 by decide,flatten_replicate_add,←List.append_assoc]
    have alt : joinAt a 6 B R ∈ fixedWords T := by
      rw [joinAt]
      unfold B
      rw [List.append_assoc F,←flatten_replicate_add]
      simpa only [ten,show 4+6=10 by decide] using (show F++ten a++R ∈ fixedWords T by rw [r];exact mem)
    by_contra! early
    have z := h.solve_old_six (inferInstance : Splice6 T) lb ix front ha fixed sub ex' alt hi
      (by unfold B;rw [List.length_append,length_flatten_replicate];omega) tg
    exact Bool.noConfusion (z.symm.trans bit)
  have protect {c D J : Wd m} (hc : Selection.Root T k c) (place : O.w = D++ten c++J)
      (later : E.length ≤ D.length) (early : (D++ten c).length ≤ (O.s i).start) :
      ReachesLeft (g.v x).w X E := by
    obtain ⟨W,u,v,wide⟩ := g.near_protect hi bit before place hc early
    rcases le_total W.length P.length with short|long
    · exact ⟨W,v,(List.prefix_of_prefix_length_le u po short).trans px,by omega⟩
    exact ⟨P,(List.prefix_of_prefix_length_le po u long).trans v,px,by omega⟩
  by_cases far : F.length+8*a.length ≤ (O.s i).start
  · obtain ⟨L,B,e⟩ := lit
    have place : O.w=E++L++ten b++(B++(List.replicate 2 a).flatten++Q) := by
      rw [ex,show 10=7+3 by decide,flatten_replicate_add]
      conv => lhs;arg 1;arg 2;arg 2;rw [List.replicate_succ,List.flatten_cons];arg 1;rw [←e]
      simp only [E,List.append_assoc]
    have sz := congrArg List.length e
    simp only [List.length_append] at sz
    exact protect hb place (by simp only [List.length_append]; exact Nat.le_add_right ..)
      (by simp only [List.length_append];omega)
  have stop := ix.stop_in_power (z:=8*a.length) ha (TailChart.fixed_strip (by omega) fixed).1
    sub ex hi (by omega) (by omega)
  let J : Span := ⟨(O.s i).start-a.length,(O.s i).width⟩
  have js : J.start+a.length=(O.s i).start := by simp only [J];omega
  have jw : J.width=(O.s i).width := rfl
  have rich45 : Square.Rich (nextRoots T hn) O.w (p i) J :=
    (Index.block_shift ex (by decide)).symm.rich45 (ix.rich45 hi) (by omega) (by omega)
      (by omega) rfl
  have bar := LetterBlock.bar rich45
  have wide := rich45.width
  have near := bar.smaller_contact (ix.bar hi) (by omega)
  unfold Span.contact Span.stop at near
  obtain ⟨L,c,B,hc,pc,sl,place⟩ := Bridge.block (d:=20*p i) (e:=0) bar (by omega)
  by_cases after : E.length ≤ L.length
  · exact protect hc place after (by rw [List.length_append,ten,length_flatten_replicate];omega)
  have endp : (O.s i).start+20*p i ≤ F.length+8*a.length := by omega
  obtain ⟨L',c',B',hc',pc',sl',place'⟩ := Bridge.block (d:=0) (e:=0) (ix.bar hi) (by omega)
  obtain ⟨N',d',R',hd',pd',sn',pn'⟩ := Bridge.block (d:=10*p i) (e:=0) (ix.bar hi) (by omega)
  have m : L'++ten c' <+: O.w := ⟨_,place'.symm⟩
  have n : N' <+: O.w := ⟨ten d'++R',by rw [← List.append_assoc];exact pn'.symm⟩
  have cn : L'++ten c' = N' := by
    rw [List.prefix_iff_eq_take.mp m,List.prefix_iff_eq_take.mp n]
    congr 1
    rw [List.length_append,ten,length_flatten_replicate,pc']
    omega
  have rel : L'++ten c'++ten d' <+: P := by
    rw [cn]
    exact List.prefix_of_prefix_length_le (show N'++ten d' <+: O.w from ⟨_,pn'.symm⟩)
      po (by rw [List.length_append,ten,length_flatten_replicate];omega)
  have reach := carry_pair (s:=(O.s i).start) word cut small free free' hc' hd' rel
    (by omega) (by omega) (by omega) (by omega)
  have z := prevent_early lb ha fixed sub mem ix h front tg po px hi (by omega) reach line fr
  exact Bool.noConfusion (z.symm.trans bit)

set_option maxHeartbeats 1800000 in
theorem strong_dense [Stable T] [ForkActive T] [Splice6 T] (mix : Mix T) (lb : 191 ≤ n) (odd : n%2=1)
    (sel : Selection.UpTo T k) (pos : 0 < k)
    (ha : NewFree T a) (fixed : Z ∈ fixedWords T) (sub : ten a <:+: Z)
    (thick : ¬QuietPowers T a 36) (opp : Opposed T a) (none : ¬OpposedStrong T a)
    (fr : FracPower a K) (long : 13*a.length < K.length)
    (fj : FracPower (invRev a) J) (deep : 4*a.length ≤ J.length)
    (mem : F++K++I ∈ fixedWords T) (right : invRev I++(J++U) ∈ fixedWords T)
    (bound : ∀ c P Z, F++K=P++[c] → J++U=invRev [c]++Z → False)
    :
    F++K.take (7*a.length+1) <+: Decided.rule227 lb T ((F++K++I)++(invRev I++(J++U))) := by
  have hn : 1 ≤ n := by omega
  have old := (Decided.fixed_spec227 lb odd sel pos).1
  obtain ⟨L,D₁,D₂,D₃,R,tri,cut,cutR,word⟩ := T.toTower.ih10_step le_rfl
    (old.ih2 mem) (old.ih2 right) bound
  have left : L <+: F++K++I := by
    rw [cut,List.append_assoc];exact List.prefix_append _ _
  have rear : R <:+ invRev I++(J++U) := by
    rw [cutR,←List.append_assoc];exact List.suffix_append _ _
  have oldZ := (TailChart.fixed_strip (by omega) fixed).1
  have can : L++D₃++R ∈ T.Can k := by rw [←word];exact T.toTower.can_mem k le_rfl _
  obtain ⟨M,P,D,X,c,band,cls,pM,e,free,root,run,ax⟩ :=
    one_turn_only mix lb odd mem right left rear tri.2.2.1 can
      (fun _ hc _ xs rc => left_line hn ha oldZ sub tri.1 fr (by omega) ⟨F,cut⟩ hc xs rc)
      (fun _ hc _ xs rc => right_line hn ha oldZ sub tri.2.1 fj deep ⟨U,cutR⟩ hc xs rc) opp none
  have lenX := opp.no_cycle hn ha oldZ sub root ax run
  have free' : Sec72.Free (nextRoots T hn).set 10 D₁ :=
    fun b h => tri.1.2 b h.prim (fun j _ hj => h.fresh j hj)
  have lenY := short_free lb ha fixed sub thick cut fr (by omega) free'
  have total := congrArg List.length cut
  simp only [e,List.length_append] at total
  have greater : F.length ≤ (P++D).length := by rw [List.length_append];omega
  have pre : P++D <+: F++K := ⟨X++D₁,by simp only [cut,e,List.append_assoc]⟩
  obtain ⟨W,ew⟩ := List.prefix_of_prefix_length_le (List.prefix_append F K) pre greater
  have pw : W <+: K := by
    obtain ⟨A,f⟩ := pre
    rw [←ew,List.append_assoc] at f
    exact ⟨A,List.append_cancel_left f⟩
  have wide := congrArg List.length ew
  rw [List.length_append,List.length_append] at wide
  have lenD := short_free lb ha fixed sub thick ew (Sec72.fracPower_infix fr pw.isInfix) (by omega) free
  have plen : F.length+10*a.length ≤ P.length := by omega
  obtain ⟨j,hit⟩ := S44.rot_pow_prefix (k:=13) ha.1.length_pos fr long.le
  obtain ⟨fresh,W₀,hw,occ⟩ := ha.fixed_rotation lb fixed sub j
  obtain ⟨b,hb,lit⟩ := dense_visible lb ha fixed sub thick j
  obtain ⟨G,g⟩ := hit
  have alt : F++K = F++(List.replicate 13 (a.rotate j)).flatten++G := by
    rw [List.append_assoc F _ G,g]
  have freq : FracPower (a.rotate j) K := by
    obtain ⟨u,hu⟩ := List.IsRotated.symm (show List.IsRotated a (a.rotate j) from ⟨j,rfl⟩)
    exact S44b.frac_of_rotate u (by rw [hu];exact fr)
  obtain ⟨N,p,O,A,g₀,ix,em,h,tg,front⟩ := flex_front (by omega) band
  have comp := Computed.make g₀ ix h tg
  have code := ((Decided.band227 lb odd sel pos).mp comp).2
  rw [em] at code
  have po : P <+: O.w := by rw [em];exact pM
  have px : P <+: F++K++I := by
    rw [cut,e];simp only [List.append_assoc];exact List.prefix_append _ _
  have seen := gate_turned (H:=X) lb fresh hw occ mem ix h front tg po px alt (by rw [cut,e])
    (by rw [List.length_rotate];exact lenX) free free' freq hb lit (by rw [List.length_rotate];exact plen)
  have ee (W : Wd m) : Decided.rule227 lb T W = Decided.rule227 lb T (T.can k W) := old.can_ext _
  have agree := (Decided.spec227 lb T M).equal227 (Decided.spec227 lb T (L++D₃++R)) lb odd sel pos cls
  change Decided.rule227 lb T M = Decided.rule227 lb T (L++D₃++R) at agree
  rw [ee,word,←agree,code]
  obtain ⟨C,u,v,w⟩ := seen
  have left : F++K.take (7*a.length+1) <+: F++K++I := by
    have x : F++K.take (7*a.length+1) <+: F++K :=
      ⟨K.drop (7*a.length+1),by rw [List.append_assoc,List.take_append_drop]⟩
    exact x.trans (List.prefix_append _ _)
  rw [List.length_append,length_flatten_replicate,List.length_rotate] at w
  exact (List.prefix_of_prefix_length_le left v (by rw [List.length_append,List.length_take];omega)).trans u

end Burnside253.Paths.Hub

namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
  {F H R a S X Y C W b P V Q : Wd m}

private theorem splitLong (P Q : Wd m) : ∃ L I R, P = L++I ∧ Q=invRev I++R ∧
    ∀ c X Y, L=X++[c] → R=invRev [c]++Y → False := by
  by_cases step : ∃ c X Y, P=X++[c] ∧ Q=invRev [c]++Y
  · obtain ⟨c,X,Y,rfl,rfl⟩ := step
    obtain ⟨L,I,R,h,g,test⟩ := splitLong X Y
    exact ⟨L,I++[c],R,by rw [h,List.append_assoc],by rw [FreeGroup.invRev_append,g,List.append_assoc],test⟩
  exact ⟨P,[],Q,by simp,by simp [invRev], fun c X Y u v => step ⟨c,X,Y,u,v⟩⟩
termination_by P.length
decreasing_by simp_all only [List.length_append,List.length_singleton];omega

private theorem attachLong {J U Z : Wd m} (fv : 0 < V.length) (fj : 0 < J.length)
    (test : ∀ c X Y, Z++V=X++[c] → J=invRev [c]++Y → False) :
    ∀ c X Y, F++Z++V=X++[c] → J++U=invRev [c]++Y → False := by
  intro c X Y u v
  rw [List.append_assoc] at u
  have lt : [c] <:+ Z++V := List.suffix_of_suffix_length_le
    (show [c] <:+ F++(Z++V) from ⟨X,u.symm⟩) (List.suffix_append _ _)
    (by rw [List.length_singleton,List.length_append];omega)
  have rt : invRev [c] <+: J := List.prefix_of_prefix_length_le
    (show invRev [c] <+: J++U from ⟨Y,v.symm⟩) (List.prefix_append _ _)
    (by rw [FreeGroup.invRev_length,List.length_singleton];omega)
  obtain ⟨L,l⟩ := lt
  obtain ⟨R,r⟩ := rt
  exact test c L R l.symm r.symm

theorem RecoverArm.strong_recover (h : RecoverArm T (F++H++R) (F++C) W b)
    (ready : Ready T (withRoots T) F H R a S)
    (sub : C++W <+: (List.replicate n a).flatten)
    (large : 110*a.length < C.length+W.length)
    (hb : Selection.Root T k b) (lt : a.length < b.length)
    (a1 : 8*a.length < W.length) (wide : b.length ≤ W.length) (largeQ : 4*a.length ≤ b.length)
    (sh : H.length+17*a.length < C.length+W.length)
    (back : ∀ {F V J K U : Wd m}, FracPower a V → 13*a.length < V.length →
      FracPower (invRev a) J → 4*a.length ≤ J.length →
      F++V++K ∈ T.Can k → invRev K++(J++U) ∈ T.Can k →
      (∀ c X Y, F++V=X++[c] → J++U=invRev [c]++Y → False) →
      F++V.take (7*a.length+1) <+: T.can k ((F++V++K)++(invRev K++(J++U)))) : False := by
  obtain ⟨K,J,U,old,other,pow,wide,eq⟩ := h
  obtain ⟨L,I,J',c,j,test⟩ := splitLong C J
  have fis : I++W <:+: C++W := by rw [c,List.append_assoc];exact List.infix_append_right
  have pf : FracPower a (I++W) := ⟨n,fis.trans sub.isInfix⟩
  have pg := Sec72.fracPower_infix pow (show I++W <:+: invRev J++W by
    rw [j,FreeGroup.invRev_append,FreeGroup.invRev_invRev,List.append_assoc];exact List.infix_append_right)
  have cap := near_limit ready.pos ready.root hb lt pf pg
  rw [List.length_append] at cap
  rw [j,List.length_append,FreeGroup.invRev_length] at wide
  rw [c,List.length_append] at large sh
  have ls : L <+: (List.replicate n a).flatten := (List.prefix_append L I).trans
    ((List.prefix_append _ _).trans (by rw [← c];exact sub))
  obtain ⟨V,hv⟩ := List.prefix_of_prefix_length_le
    (show H <+: (List.replicate n a).flatten from ⟨S,ready.eq⟩) ls (by omega)
  have size := congrArg List.length hv
  rw [List.length_append] at size
  have pv : FracPower a V := ⟨n,(show V <:+: L by rw [←hv];exact List.infix_append_right).trans ls.isInfix⟩
  have pJ : FracPower (invRev b) J' := Sec72.fracPower_infix (fracPower_invRev pow) (by
    rw [FreeGroup.invRev_append,FreeGroup.invRev_invRev,j]
    exact List.infix_append_right.trans List.infix_append_right)
  let T₀ := I++W++invRev K
  have eL : F++C++W++invRev K = F++H++V++T₀ := by simp only [T₀,c,←hv,List.append_assoc]
  have eR : K++invRev W++(J++U) = invRev T₀++(J'++U) := by
    simp only [T₀,j,FreeGroup.invRev_append,FreeGroup.invRev_invRev,List.append_assoc]
  rw [eL,eR] at eq
  rw [eL] at old
  rw [eR] at other
  rw [←hv] at test
  have fJ : FracPower b (invRev J'++(I++W)) := by
    rw [j,FreeGroup.invRev_append,FreeGroup.invRev_invRev,List.append_assoc] at pow
    exact pow
  have piece := cycle_prior fJ pf (by rw [List.length_append];omega) (by omega)
  have e : J'.take b.length ++ (J'.drop b.length ++ U) = J'++U := by
    rw [←List.append_assoc,List.take_append_drop]
  have len : 4*a.length ≤ (J'.take b.length).length := by rw [List.length_take];omega
  have lower := ready.large
  let H₀ := H.take (H.length-7*a.length)
  let H₁ := H.drop (H.length-7*a.length)
  have split : H₀++H₁=H := List.take_append_drop ..
  have len₁ : H₁.length = 7*a.length := by unfold H₁;rw [List.length_drop];omega
  have len₀ := congrArg List.length split
  rw [List.length_append] at len₀
  have part : H₁++V <:+ L := by
    refine ⟨H₀,?_⟩
    rw [←List.append_assoc,split,hv]
  have pv' : FracPower a (H₁++V) := ⟨n,part.isInfix.trans ls.isInfix⟩
  have adj : F++H₀++(H₁++V) = F++H++V := by rw [←List.append_assoc,List.append_assoc F,split]
  have ban := attachLong (F:=F) (U:=U) (by omega) (by omega) test
  rw [←e] at ban other
  rw [←adj] at old ban
  have before := back pv' (by rw [List.length_append];omega) piece len old other ban
  rw [adj,show 7*a.length+1=H₁.length+1 by omega,List.take_length_add_append,
    ←List.append_assoc,List.append_assoc F H₀,split,e] at before
  rw [eq] at before
  obtain ⟨Z,z⟩ := before
  have rv : V.take 1++Z = R := by rw [List.append_assoc] at z;exact List.append_cancel_left z
  have suffix : H++V.take 1 <+: L := ⟨V.drop 1,by rw [List.append_assoc,List.take_append_drop,hv]⟩
  have yes : FracPower a (H++V.take 1) := ⟨n,(suffix.trans ls).isInfix⟩
  have vanish := (ready.maximal.2 [] (V.take 1) F Z (by simp) rv.symm
    ⟨a,(at_root (D:=withRoots T) rfl ready.pos).mpr ready.root,by simpa using yes⟩).2
  have bad := congrArg List.length vanish
  rw [List.length_take,List.length_nil] at bad
  omega


end Burnside253.Paths.WindowTurn

namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
open Decided (fixedWords)
open First BurnsideOdd.S71d Burnside253.Stage
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
  {T' : TowerFull m n 10 0 ((k+1 : ℕ) : ℕ∞)}
  {a b C W I Z c L R P Q : Wd m}

set_option maxHeartbeats 1200000 in
theorem RecoverArm.force_opposed_strong [Stable T] [ForkActive T] [Splice6 T] (mix : Mix T) (lb : 191 ≤ n) (odd : n%2=1)
    (sel : Selection.UpTo T k) (pos : 0 < k)
    (can : T'.Can (k+1) = fixedWords T)
    (rels : ∀ j, j ≤ k+1 → T'.Rel j = (setData T (withRoots T)).Rel j)
    {F H R S : Wd m}
    (h : RecoverArm T' (F++H++R) (F++C) W b)
    (ready : Ready T' (withRoots T') F H R a S)
    (sub : C++W <+: (List.replicate n a).flatten)
    (large : 110*a.length < C.length+W.length)
    (hb : Selection.Root T' (k+1) b) (lt : a.length < b.length)
    (fr : FracPower b W) (wide : 8*a.length < W.length) (wideQ : b.length ≤ W.length) (largeQ : 4*a.length ≤ b.length)
    (sh : H.length+17*a.length < C.length+W.length) :
    OpposedStrong T a := by
  have six : Splice6 T := inferInstance
  have opp := h.five_opposed six lb odd sel pos can rels ready sub large hb lt fr wide wideQ largeQ (by omega)
  by_contra none
  have one : 1 ≤ n := by omega
  have thick := h.dense_four six lb odd sel pos can rels ready sub (by omega) hb lt fr wide wideQ largeQ (by omega)
  have ha := ready.root
  have na : NewFree T a := ⟨ha.prim,ha.red,fun j hj => by rw [←rels j hj];exact ha.fresh j hj⟩
  obtain ⟨Z,za,hit⟩ := ha.short one
  rw [can] at za
  apply h.strong_recover ready sub large hb lt wide wideQ largeQ sh
  intro G V J K U fv size fj deep x y no
  rw [can] at x y
  rw [near_rule lb odd sel pos can rels]
  exact strong_dense mix lb odd sel pos na za hit thick opp none fv size fj deep x y no

#print axioms RecoverArm.force_opposed_strong
end Burnside253.Paths.WindowTurn
end
