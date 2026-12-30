module
public import LateBand

@[expose] public section

-- Burnside253/NarrowFive
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! A shift of the first switched site gives an upper bound on the
propagation of the descending solution. The free end of the old
triangle and the preceding copy of the same site share one period. -/

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Burnside253.Step (withRoots)
open Descending (Chain entry live)
open Decided (fixedWords)
open Square (Span)
variable {m n k N i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {X : Config m} {p : ℕ → ℕ} {L U W Z a : Wd m} {A : Chain}
    {g : Cube T (withRoots T) hn N p X}

/-- The last site before the shifted copy has midpoint strictly
before the second start. This is enough for the local zero test. -/
theorem Records.solve_shift_six [Stable T] (h : Records g A)
    (mix : Splice6 T) (lb : 191 ≤ n) (ix : Index (nextRoots T hn) N p X)
    (frontier : ∀ d, Forward ix d) (ha : NewFree T a) (fixed : Z ∈ fixedWords T) (sub : ten a <:+: Z)
    (ex : X.w = L++(List.replicate 6 a).flatten++U)
    (other : joinAt a 6 L W ∈ fixedWords T)
    (head : On N i) (bound : (X.s i).start = L.length+2*a.length)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j) :
    Incoming.solve A n i = false := by
  have old := (TailChart.fixed_strip (by omega) fixed).1
  have pa := ha.1.length_pos
  have stop := ix.stop_in_power (z:=2*a.length) ha old sub ex head bound.le (by omega)
  let J : Span := ⟨(X.s i).start+a.length,(X.s i).width⟩
  have js : J.start=(X.s i).start+a.length := rfl
  have je : J.stop=(X.s i).stop+a.length := by unfold Span.stop;simp [J];omega
  have rich45 : Square.Rich (nextRoots T hn) X.w (p i) J :=
    (Index.block_shift ex (by decide)).rich45 (ix.rich45 head) (by omega) (by omega) (by omega) rfl
  have bar := LetterBlock.bar rich45
  have earlier {t : ℕ} (ht : On N t) (before : (X.s t).start < J.start) :
      Incoming.step A n zero t = false := by
    have ov := ((ix.bar ht).contact bar before).1
    have wid := ix.width_lower ht
    unfold Span.contact Span.stop at ov
    exact mix_left mix h ix frontier tg lb ha fixed sub other ex ht
      (by unfold Span.stop;omega)
  by_cases hit : ∃ u, On N u ∧ X.s u=J ∧ p u=p i
  · obtain ⟨u,hu,st,per⟩ := hit
    have lt : i < u := lt_of_not_ge (fun bad => by
      have := (ix.le_start hu head).mp bad
      rw [st] at this
      omega)
    obtain ⟨t,it,tu,drop⟩ := Incoming.drop_between lt per
    have on : On N t := ⟨head.1.trans_le it,tu.le.trans hu.2⟩
    apply Incoming.segment_zero (h.isOn.mpr on) _ _ head.1 it
    · intro v lv vt
      have hv : On N v := ⟨lv,vt.trans on.2⟩
      exact earlier hv (by rw [←st];exact (ix.strict hv hu (lt_of_le_of_lt vt tu)).1)
    · right
      have on' : On N (t+1) := ⟨by omega,Nat.le_trans tu hu.2⟩
      rwa [h.period _ (h.isOn.mpr on'),h.period _ (h.isOn.mpr on)]
  obtain ⟨t,it,ot,first,late⟩ := Index.final_before X (u:=J.start-1) head (by omega)
  have order : (X.s t).start < J.start := by omega
  apply Incoming.segment_zero (h.isOn.mpr ot) _ _ head.1 it
  · intro v lv vt
    have hv : On N v := ⟨lv,vt.trans ot.2⟩
    exact earlier hv (lt_of_le_of_lt ((ix.le_start hv ot).mp vt) order)
  left
  by_cases nxt : On N (t+1)
  swap
  · exact .inl (fun e => nxt (h.isOn.mp e))
  have after : J.start < (X.s (t+1)).start := by
    have := late nxt
    by_contra! bad
    obtain ⟨eq,pq⟩ := (ix.bar nxt).inject bar (by omega)
    exact hit ⟨_,nxt,eq,pq⟩
  obtain ⟨D,c,e,R,hc,he,split,lh,le⟩ := hidden_two_tens bar rich45.width
  have h₁ := ((ix.bar ot).contact bar order).2
  have h₂ := (bar.contact (ix.bar nxt) after).1
  exact (h.silent_pair ot nxt split hc he (by unfold Span.contact at h₁;omega)
    (by have := rich45.width; unfold Span.contact Span.stop at h₂;omega)).1

end Burnside253.Paths.Track

namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Track
open Burnside253.Step (withRoots)
open Decided (fixedWords)
open Descending (Chain entry live)
open Square (Span)
variable {m n k N i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {O : Config m} {p : ℕ → ℕ}
    {X Y Z a b P Q U V F G H K J I L W D : Wd m}
    {A : Chain} {g : Cube T (withRoots T) hn N p O}

private theorem shift_four_window {s d : ℕ}
    (word : D = F++(List.replicate 11 a).flatten++G)
    (lo : F.length ≤ s) (hi : s+d ≤ F.length+7*a.length) :
    (D.drop s).take d = (D.drop (s+4*a.length)).take d := by
  have one (x : ℕ) (l : F.length ≤ x) (h : x+d ≤ F.length+10*a.length) :
      (D.drop x).take d = (D.drop (x+a.length)).take d := by
    have u := block_window (z:=x-F.length) (d:=d) word (by omega)
    rwa [←Nat.add_assoc,Nat.add_sub_of_le l] at u
  rw [one s lo (by omega),one (s+a.length) (by omega) (by omega),
    one (s+a.length+a.length) (by omega) (by omega),
    one (s+a.length+a.length+a.length) (by omega) (by omega),
    show s+a.length+a.length+a.length+a.length=s+4*a.length by omega]

private theorem carry_four {s : ℕ}
    (word : D = F++(List.replicate 11 a).flatten++G)
    (cut : D = P++U) (free : FreeMod n T.Rel 10 k U)
    (hb : Selection.Root T k b) (sub : L++ten b <+: P)
    (st : L.length=s) (lo : F.length ≤ s)
    (hi : s+10*b.length ≤ F.length+7*a.length) :
    s+4*a.length ≤ P.length := by
  by_contra! short
  have piece : L++ten b <+: D := sub.trans ⟨U,cut.symm⟩
  have eq : (D.drop s).take (ten b).length = ten b := by
    obtain ⟨R,r⟩ := piece
    rw [←r,←st,List.append_assoc,List.drop_left,List.take_left]
  rw [shift_four_window word lo (by rw [ten,length_flatten_replicate];omega)] at eq
  rw [cut,show s+4*a.length=P.length+(s+4*a.length-P.length) by omega,
    List.drop_length_add_append] at eq
  apply free.2 b hb.prim (fun j _ hj => hb.fresh j hj)
  change ten b <:+: U
  rw [←eq]
  exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix

theorem prevent_early [Stable T] [Splice6 T] (lb : 191 ≤ n)
    (ha : NewFree T a) (fixed : Z ∈ fixedWords T) (sub : ten a <:+: Z)
    (mem : X ∈ fixedWords T) (ix : Index (nextRoots T hn) N p O) (h : Records g A)
    (front : ∀ d, Forward ix d) (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (po : P <+: O.w) (px : P <+: X)
    (on : On N i) (lo : F.length+2*a.length ≤ (O.s i).start)
    (hi : (O.s i).start+4*a.length ≤ P.length)
    (line : P <+: F++V) (fr : FracPower a V) :
    Incoming.solve A n i = false := by
  let w := (O.s i).start - F.length - 2*a.length
  have len : F.length+w+2*a.length=(O.s i).start := by unfold w;omega
  have lim := line.length_le
  rw [List.length_append] at lim
  have more : 6*a.length ≤ (V.drop w).length := by rw [List.length_drop];omega
  obtain ⟨j,q⟩ := S44.rot_pow_prefix (k:=6) ha.1.length_pos
    (Sec72.fracPower_infix fr (List.drop_suffix w V).isInfix) more
  obtain ⟨root,Z',fz,hit⟩ := ha.fixed_rotation lb fixed sub j
  let B := F++V.take w
  have bl : B.length=F.length+w := by unfold B;rw [List.length_append,List.length_take];omega
  have seen : B++(List.replicate 6 (a.rotate j)).flatten <+: F++V := by
    obtain ⟨R,r⟩ := q
    refine ⟨R,?_⟩
    rw [List.append_assoc,r]
    unfold B
    rw [List.append_assoc,List.take_append_drop]
  have yes := List.prefix_of_prefix_length_le seen line
    (by rw [List.length_append,bl,length_flatten_replicate,List.length_rotate];omega)
  obtain ⟨Q,q⟩ := yes.trans po
  obtain ⟨W,r⟩ := yes.trans px
  have alt : joinAt (a.rotate j) 6 B W ∈ fixedWords T := by rw [joinAt,r];exact mem
  exact h.solve_shift_six (inferInstance : Splice6 T) lb ix front root fz hit q.symm alt on
    (by rw [bl,List.length_rotate,len]) tg

set_option maxHeartbeats 1600000 in
theorem five_gate [Stable T] [Splice6 T] (lb : 191 ≤ n)
    (ha : NewFree T a) (fixed : Z ∈ fixedWords T) (sub : ten a <:+: Z)
    (mem : X ∈ fixedWords T) (ix : Index (nextRoots T hn) N p O) (h : Records g A)
    (front : ∀ d, Forward ix d) (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (po : P <+: O.w) (px : P <+: X)
    (word : F++V = F++(List.replicate 11 a).flatten++G)
    (cut : F++V = P++U) (free : FreeMod n T.Rel 10 k U)
    (fr : FracPower a V) (hb : Selection.Root T k b) (lit : ten b <:+: a) :
    ReachesLeft (g.v (Incoming.solve A n)).w X (F++(List.replicate 6 a).flatten) := by
  let E := F++(List.replicate 6 a).flatten
  have el : E.length=F.length+6*a.length := by unfold E; rw [List.length_append,length_flatten_replicate]
  have pa := ha.1.length_pos
  have big : F++ten a <+: P := by
    have dec : F++V=F++ten a++(a++G) := by
      rw [word,show 11=10+1 by decide,flatten_replicate_add,S41.pow_one]
      simp only [ten,List.append_assoc]
    have len : (F++ten a).length ≤ P.length := by
      by_contra! bad
      have suf : a++G <:+ F++V := ⟨_,dec.symm⟩
      have last : U <:+ F++V := ⟨P,cut.symm⟩
      have hp := congrArg List.length (dec.symm.trans cut)
      simp only [List.length_append] at hp bad
      have inside := List.suffix_of_suffix_length_le suf last (by rw [List.length_append];omega)
      exact free.2 b hb.prim (fun _ _ hj => hb.fresh _ hj)
        (lit.trans (List.infix_append_left.trans inside.isInfix))
    exact List.prefix_of_prefix_length_le (show F++ten a <+: F++V from ⟨_,dec.symm⟩)
      (show P <+: F++V from ⟨_,cut.symm⟩) len
  have plen := big.length_le
  rw [List.length_append,ten,length_flatten_replicate] at plen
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
  by_cases far : F.length+7*a.length ≤ (O.s i).start
  · obtain ⟨L,B,e⟩ := lit
    have place : O.w=E++L++ten b++(B++(List.replicate 3 a).flatten++Q) := by
      rw [ex,show 10=6+4 by decide,flatten_replicate_add]
      conv => lhs;arg 1;arg 2;arg 2;rw [List.replicate_succ,List.flatten_cons];arg 1;rw [←e]
      simp only [E,List.append_assoc]
    have sz := congrArg List.length e
    simp only [List.length_append] at sz
    exact protect hb place (by simp only [List.length_append]; exact Nat.le_add_right ..)
      (by simp only [List.length_append];omega)
  have stop := ix.stop_in_power (z:=7*a.length) ha (TailChart.fixed_strip (by omega) fixed).1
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
  obtain ⟨L,c,B,hc,pc,sl,place⟩ := Bridge.block (d:=10*p i) (e:=0) bar (by omega)
  by_cases after : E.length ≤ L.length
  · exact protect hc place after (by rw [List.length_append,ten,length_flatten_replicate];omega)
  have endp : (O.s i).start+10*p i ≤ F.length+7*a.length := by omega
  obtain ⟨L',c',B',hc',pc',sl',place'⟩ := Bridge.block (d:=0) (e:=0) (ix.bar hi) (by omega)
  have rel : L'++ten c' <+: P :=
    List.prefix_of_prefix_length_le (show L'++ten c' <+: O.w from ⟨_,place'.symm⟩) po
      (by rw [List.length_append,ten,length_flatten_replicate];omega)
  have reach := carry_four (s:=(O.s i).start) word cut free hc' rel
    (by omega) (by omega) (by omega)
  have z := prevent_early lb ha fixed sub mem ix h front tg po px hi (by omega) reach
    (show P <+: F++V from ⟨_,cut.symm⟩) fr
  exact Bool.noConfusion (z.symm.trans bit)

open WindowTurn
open FreeGroup (invRev)

theorem dense_five [Stable T] [Splice6 T] (lb : 191 ≤ n) (odd : n%2=1)
    (sel : Selection.UpTo T k) (pos : 0 < k)
    (ha : NewFree T a) (fixed : Z ∈ fixedWords T) (sub : ten a <:+: Z)
    (thick : ¬QuietPowers T a 36)
    (fr : FracPower a K) (long : 11*a.length < K.length)
    (mem : F++K++I ∈ fixedWords T) (right : invRev I++J ∈ fixedWords T)
    (bound : ∀ c P Z, F++K=P++[c] → J=invRev [c]++Z → False)
    (band : Flexible T (by omega) (T.can k ((F++K++I)++(invRev I++J)))) :
    F++K.take (6*a.length+1) <+: Decided.rule227 lb T ((F++K++I)++(invRev I++J)) := by
  have old := (Decided.fixed_spec227 lb odd sel pos).1
  obtain ⟨L,D₁,D₂,D₃,R,tri,cut,_,word⟩ := T.toTower.ih10_step le_rfl
    (old.ih2 mem) (old.ih2 right) bound
  obtain ⟨j,hit⟩ := S44.rot_pow_prefix (k:=11) ha.1.length_pos fr long.le
  obtain ⟨fresh,W,hw,occ⟩ := ha.fixed_rotation lb fixed sub j
  obtain ⟨c,hc,lit⟩ := dense_visible lb ha fixed sub thick j
  obtain ⟨G,g⟩ := hit
  have alt : F++K = F++(List.replicate 11 (a.rotate j)).flatten++G := by
    rw [List.append_assoc F _ G,g]
  have run : FracPower (a.rotate j) K := by
    obtain ⟨u,hu⟩ := List.IsRotated.symm (show List.IsRotated a (a.rotate j) from ⟨j,rfl⟩)
    exact S44b.frac_of_rotate u (by rw [hu];exact fr)
  obtain ⟨N,p,O,A,g₀,ix,e,h,tg,front⟩ := flex_front (by omega) band
  have comp := Computed.make g₀ ix h tg
  have code := ((Decided.band227 lb odd sel pos).mp comp).2
  rw [e] at code
  have l : L <+: O.w := by
    rw [e,word]
    exact (List.prefix_append _ _).trans (List.prefix_append _ _)
  have r : L <+: F++K++I :=
    (show L <+: F++K from ⟨D₁,cut.symm⟩).trans (List.prefix_append _ _)
  have seen := five_gate lb fresh hw occ mem ix h front tg l r alt cut tri.1 run hc lit
  have ee (W : Wd m) : Decided.rule227 lb T W = Decided.rule227 lb T (T.can k W) := old.can_ext _
  rw [ee,code]
  obtain ⟨C,u,v,w⟩ := seen
  have left : F++K.take (6*a.length+1) <+: F++K++I := by
    have x : F++K.take (6*a.length+1) <+: F++K :=
      ⟨K.drop (6*a.length+1),by rw [List.append_assoc,List.take_append_drop]⟩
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

private theorem splitFive (P Q : Wd m) : ∃ L I R, P = L++I ∧ Q=invRev I++R ∧
    ∀ c X Y, L=X++[c] → R=invRev [c]++Y → False := by
  by_cases step : ∃ c X Y, P=X++[c] ∧ Q=invRev [c]++Y
  · obtain ⟨c,X,Y,rfl,rfl⟩ := step
    obtain ⟨L,I,R,h,g,test⟩ := splitFive X Y
    exact ⟨L,I++[c],R,by rw [h,List.append_assoc],by rw [FreeGroup.invRev_append,g,List.append_assoc],test⟩
  exact ⟨P,[],Q,by simp,by simp [invRev], fun c X Y u v => step ⟨c,X,Y,u,v⟩⟩
termination_by P.length
decreasing_by simp_all only [List.length_append,List.length_singleton];omega

private theorem attachFive {J U Z : Wd m} (fv : 0 < V.length) (fj : 0 < J.length)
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

theorem RecoverArm.five_recover (h : RecoverArm T (F++H++R) (F++C) W b)
    (ready : Ready T (withRoots T) F H R a S)
    (sub : C++W <+: (List.replicate n a).flatten)
    (large : 110*a.length < C.length+W.length)
    (hb : Selection.Root T k b) (lt : a.length < b.length)
    (a1 : 8*a.length < W.length) (wide : b.length ≤ W.length) (largeQ : 4*a.length ≤ b.length)
    (sh : H.length+16*a.length < C.length+W.length)
    (back : ∀ {F V J K U : Wd m}, FracPower a V → 11*a.length < V.length →
      FracPower (invRev a) J → 4*a.length ≤ J.length →
      F++V++K ∈ T.Can k → invRev K++(J++U) ∈ T.Can k →
      (∀ c X Y, F++V=X++[c] → J++U=invRev [c]++Y → False) →
      F++V.take (6*a.length+1) <+: T.can k ((F++V++K)++(invRev K++(J++U)))) : False := by
  obtain ⟨K,J,U,old,other,pow,wide,eq⟩ := h
  obtain ⟨L,I,J',c,j,test⟩ := splitFive C J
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
  let H₀ := H.take (H.length-6*a.length)
  let H₁ := H.drop (H.length-6*a.length)
  have split : H₀++H₁=H := List.take_append_drop ..
  have len₁ : H₁.length = 6*a.length := by unfold H₁;rw [List.length_drop];omega
  have len₀ := congrArg List.length split
  rw [List.length_append] at len₀
  have part : H₁++V <:+ L := by
    refine ⟨H₀,?_⟩
    rw [←List.append_assoc,split,hv]
  have pv' : FracPower a (H₁++V) := ⟨n,part.isInfix.trans ls.isInfix⟩
  have adj : F++H₀++(H₁++V) = F++H++V := by rw [←List.append_assoc,List.append_assoc F,split]
  have ban := attachFive (F:=F) (U:=U) (by omega) (by omega) test
  rw [←e] at ban other
  rw [←adj] at old ban
  have before := back pv' (by rw [List.length_append];omega) piece len old other ban
  rw [adj,show 6*a.length+1=H₁.length+1 by omega,List.take_length_add_append,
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
theorem RecoverArm.five_opposed [Stable T] (six : Splice6 T) (lb : 191 ≤ n) (odd : n%2=1)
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
    (sh : H.length+16*a.length < C.length+W.length) :
    Opposed T a := by
  letI : Splice6 T := six
  by_contra none
  have one : 1 ≤ n := by omega
  have thick := h.dense_four six lb odd sel pos can rels ready sub (by omega) hb lt fr wide wideQ largeQ sh
  have ha := ready.root
  have na : NewFree T a := ⟨ha.prim,ha.red,fun j hj => by rw [←rels j hj];exact ha.fresh j hj⟩
  obtain ⟨Z,za,hit⟩ := ha.short one
  rw [can] at za
  apply h.five_recover ready sub large hb lt wide wideQ largeQ sh
  intro G V J K U fv size fj deep x y no
  rw [can] at x y
  have band := opposed_band (Stable.mix (T:=T)) odd lb na za hit none fv (by omega) fj deep x y no
  rw [near_rule lb odd sel pos can rels]
  exact dense_five lb odd sel pos na za hit thick fv size x y no band

def NarrowForkFive (T : TowerFull m n 10 0 (k : ℕ∞)) : Prop :=
  ∀ {F H R a S C W b : Wd m},
    Ready T (withRoots T) F H R a S →
    C++W <+: (List.replicate n a).flatten → 110*a.length < C.length+W.length →
    Selection.Root T k b → a.length < b.length → FracPower b W →
    RecoverArm T (F++H++R) (F++C) W b → H.length ≤ 94*a.length →
    8*a.length < W.length → b.length ≤ W.length → OneCap T a

theorem NarrowForkFive.promote [Stable T] (six : Splice6 T) (lb : 191 ≤ n) (odd : n%2=1)
    (sel : Selection.UpTo T k) (pos : 0 < k)
    (can : T'.Can (k+1) = fixedWords T)
    (rels : ∀ j, j ≤ k+1 → T'.Rel j = (setData T (withRoots T)).Rel j) :
    NarrowForkFive T' := by
  intro F H R a S C W b ready sub large hb lt fr h sh wide wideQ
  have ha := ready.root
  have fw : FracPower a W := ⟨n,List.infix_append_right.trans sub.isInfix⟩
  obtain ⟨r,x⟩ := (frac_iff ha.prim [] W []).mp fw
  obtain ⟨s,y⟩ := (frac_iff hb.prim [] W []).mp fr
  have cx : (nextRoots T' ready.pos).family.current (lineOf a ha.prim r) := ⟨_,ha,r,rfl⟩
  have cy : (nextRoots T' ready.pos).family.current (lineOf b hb.prim s) := ⟨_,hb,s,rfl⟩
  have diff : lineOf a ha.prim r ≠ lineOf b hb.prim s := fun e =>
    lt.ne (congrArg Line.p e)
  have mt := x.common y le_rfl le_rfl le_rfl le_rfl
  rw [Nat.add_sub_cancel_left,List.length_nil] at mt
  have z : W.length < a.length + b.length := (overlap cx cy diff mt).2.1
  have opp := h.five_opposed six lb odd sel pos can rels ready sub large hb lt fr wide wideQ (by omega) (by omega)
  intro I L R₀ P Q root x y
  exact opp.single lb sel can rels ha root x y

#print axioms NarrowForkFive.promote
end Burnside253.Paths.WindowTurn
end
