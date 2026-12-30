module
public import CapNine
public import LateBand
public import QuietBlocks
public import Stage30
public import Stage31
public import Stage48

@[expose] public section

-- Burnside253/TerminalSpan
section
-- SPDX-License-Identifier: GPL-3.0-only





namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open Square (Span Bar)
open FreeGroup (invRev)
open Decided (fixedWords)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {T' : TowerFull m n 10 0 ((k+1 : ℕ) : ℕ∞)} {hn : 1 ≤ n}
    {L P Q Z R X D E a b c U V M G F W Y J K : Wd m}

theorem terminal_no_long (ha : NewFree T a) (old : D ∈ T.Can k)
    (word : D=P++(List.replicate 119 a).flatten++Q)
    (calm : ¬∃ q I, Square.Rich (nextRoots T hn) D q I ∧ P.length < I.start ∧
      I.stop < P.length+119*a.length) : QuietPowers T a 52 := by
  intro c hc X fa fc
  have hc' := (Selection.root_iff hn).mp hc
  have hit : ten a <:+: D := by
    rw [word]
    exact (TowerFull.pow_prefix_le (a:=a) (by decide : 10≤119)).isInfix.trans ⟨P,Q,rfl⟩
  have short := splice_overlap hn (D:=withRoots T) rfl ha.1 ha.2.2 old hit hc fa fc
  have pos := ha.1.length_pos
  have piece : X <:+: (List.replicate 3 a).flatten := by
    obtain ⟨j,N,pr⟩ := S44b.frac_prefix_rot pos fa
    have p : X <+: (List.replicate 2 (a.rotate j)).flatten :=
      S44b.prefix_pow_comparable pr (List.prefix_refl _)
        (by rw [length_flatten_replicate,List.length_rotate];omega)
    exact p.isInfix.trans (rotation_infix a j 2)
  obtain ⟨B,C,e⟩ := piece
  let H := P++(List.replicate 20 a).flatten++B
  let S := C++(List.replicate 96 a).flatten++Q
  have place : D=H++X++S := by
    rw [word,show 119=20+(3+96) by decide,flatten_replicate_add,flatten_replicate_add,←e]
    simp only [H,S,List.append_assoc]
  have sizes := congrArg List.length e
  have len : H.length=P.length+20*a.length+B.length := by
    unfold H;rw [List.length_append,List.length_append,length_flatten_replicate]
  simp only [List.length_append,length_flatten_replicate] at sizes
  obtain ⟨r,read⟩ := (frac_iff hc'.prim H X S).mp fc
  rw [←place] at read
  obtain ⟨l,u,lo,up,run⟩ := Windows.maximal read
  have small : min u (P.length+119*a.length)-max l P.length < 2*a.length := by
    obtain ⟨H',Y,S',e',st,sz,sub⟩ := word_frame (i:=max l P.length)
      (j:=min u (P.length+119*a.length)) word (by omega) (by omega)
      (by rw [length_flatten_replicate];omega)
    have fy := Sec72.fracPower_infix
      (show FracPower a (List.replicate 119 a).flatten from ⟨119,List.infix_refl _⟩) sub
    have gy : FracPower c Y := by
      apply (frac_iff hc'.prim H' Y S').mpr
      refine ⟨r,?_⟩
      rw [←e']
      refine ⟨by omega,by have := run.bound;omega,?_⟩
      intro j jl jr
      exact run.at_pos j (by omega) (by omega)
    rw [←sz]
    exact splice_overlap hn (D:=withRoots T) rfl ha.1 ha.2.2 old hit hc fy gy
  by_contra! wide
  let I : Span := ⟨l,u-l⟩
  have st : I.start=l := rfl
  have en : I.stop=u := by change l+(u-l)=u;omega
  have cur : (nextRoots T hn).family.current (lineOf c hc'.prim r) := ⟨_,hc',r,rfl⟩
  have rich45 : Square.Rich (nextRoots T hn) D c.length I := by
    refine ⟨_,cur,rfl,?_,?_⟩
    · rw [st,en];exact run
    rw [st,en]
    apply Line.rich45_of_long
    change l+52*c.length≤u
    omega
  exact calm ⟨_,_,rich45,by omega,by omega⟩

theorem terminal_phase {j : ℕ} (pos : 1 ≤ n) (calm : QuietPowers T (a.rotate j) 52) :
    QuietPowers T (invRev a) 52 := by
  obtain ⟨u,e⟩ := List.IsRotated.symm (show List.IsRotated a (a.rotate j) from ⟨j,rfl⟩)
  have h : QuietPowers T a 52 := e ▸ calm.rotate u
  intro c hc X fa fc
  have root := ((Selection.root_iff pos).mp hc).inverse le_rfl
  have fx := fracPower_invRev fa
  rw [FreeGroup.invRev_invRev] at fx
  have cut := h ((Selection.root_iff pos).mpr root) fx (fracPower_invRev fc)
  rwa [FreeGroup.invRev_length,FreeGroup.invRev_length] at cut

private theorem end_limit (pos : 0<E.length)
    (none : ∀ P, P <+: E → P <+: invRev K → P.length=0)
    (pre : X <+: D++E++G) (left : X <+: D++invRev K) :
    X.length ≤ D.length := by
  by_contra! bad
  have ds : D <+: D++E++G := ⟨E++G,(List.append_assoc ..).symm⟩
  obtain ⟨A,s⟩ := List.prefix_of_prefix_length_le ds pre bad.le
  have len := congrArg List.length s
  rw [List.length_append] at len
  obtain ⟨B,b⟩ := left
  rw [←s,List.append_assoc] at b
  have k : A <+: invRev K := ⟨_,List.append_cancel_left b⟩
  obtain ⟨C,c⟩ := pre
  rw [←s,List.append_assoc,List.append_assoc] at c
  have h : A <+: E++G := ⟨_,List.append_cancel_left c⟩
  have zero := none (A.take 1)
    (List.prefix_of_prefix_length_le ((List.take_prefix _ _).trans h) (List.prefix_append _ _)
      (by rw [List.length_take];omega))
    ((List.take_prefix _ _).trans k)
  rw [List.length_take] at zero
  omega

private theorem periodic_tail {s : ℕ} (hs : s+119*a.length ≤ V.length)
    (fr : FracPower a V) (pos : 0<a.length) :
    ∃ j P Q, V=P++(List.replicate 119 (a.rotate j)).flatten++Q ∧ P.length=s := by
  have f := Sec72.fracPower_infix fr (List.drop_suffix s V).isInfix
  obtain ⟨j,Q,pr⟩ := S44.rot_pow_prefix (k:=119) pos f (by rw [List.length_drop];omega)
  exact ⟨j,V.take s,Q,by rw [List.append_assoc,pr,List.take_append_drop],
    by rw [List.length_take];omega⟩

def ClearPower (T : TowerFull m n 10 0 (k : ℕ∞)) (a : Wd m) : Prop :=
  ∀ {Y L R : Wd m}, Y=L++(List.replicate 111 a).flatten++R →
    ∀ {h : 1≤n} {q I}, Square.Rich (nextRoots T h) Y q I →
      L.length < I.start → I.stop < L.length+111*a.length → False

private theorem clear_of_terminal {j : ℕ}
    (word : D=P++(List.replicate 119 (a.rotate j)).flatten++Q)
    (calm : ¬∃ q I, Square.Rich (nextRoots T hn) D q I ∧ P.length < I.start ∧
      I.stop < P.length+119*(a.rotate j).length) : ClearPower T a := by
  intro Y L R eq h q I ri low high
  let J := (List.replicate 111 a).flatten
  have sz : J.length=111*a.length := length_flatten_replicate _ _
  have occ : J <:+: (List.replicate 119 (a.rotate j)).flatten := by
    obtain ⟨i,f⟩ := List.IsRotated.symm (show List.IsRotated a (a.rotate j) from ⟨j,rfl⟩)
    have sub := rotation_infix (a.rotate j) i 111
    rw [f] at sub
    exact sub.trans (TowerFull.pow_prefix_le (by decide : 112≤119)).isInfix
  obtain ⟨A,B,e⟩ := occ
  have len := congrArg List.length e
  simp only [List.length_append,sz,length_flatten_replicate,List.length_rotate] at len
  let S := P++A
  have es : S.length=P.length+A.length := List.length_append
  have dst : D=S++J++(B++Q) := by rw [word,←e];simp only [S,List.append_assoc]
  have block : LetterBlock Y D L.length S.length J.length := by
    change Y=L++J++R at eq
    refine ⟨by rw [eq,List.length_append,List.length_append];omega,
      by rw [dst];simp only [List.length_append];omega,?_⟩
    intro i t li rt it
    have pos : i-L.length < J.length := by omega
    rw [eq,dst,show t = S.length+(i-L.length) by omega,
      show i = L.length+(i-L.length) by omega]
    simp only [Nat.add_sub_cancel_left,at_middle _ _ _ pos]
  let K : Span := ⟨I.start+S.length-L.length,I.width⟩
  have same : I.start+S.length = K.start+L.length := by simp only [K];omega
  have m := block.rich45 ri low (by omega) same (show I.width=K.width from rfl)
  apply calm
  refine ⟨_,_,m,by omega,?_⟩
  unfold Span.stop at high ⊢
  change _ + I.width < _
  rw [List.length_rotate]
  omega

/-- Transfer to the previous rank at the first disagreement in the second
product. The prefix is cut at least nine periods before the end. -/
theorem terminal_span [Stable T] (mix : Mix T) (lb : 191 ≤ n) (odd : n%2=1)
    (sel : Selection.UpTo T k) (pos : 0 < k)
    (can : T'.Can (k+1) = fixedWords T)
    (rels : ∀ j, j ≤ k+1 → T'.Rel j = (setData T (withRoots T)).Rel j)
    (split : PreviousProduct T lb)
    (ha : NewFree T a) (fr : FracPower a (V++E))
    (long : 119*a.length ≤ V.length + E.length) (wide : 9*a.length ≤ E.length)
    (old : F++V++invRev K ∈ T'.Can (k+1))
    (z : Z ∈ T'.Can (k+1)) (v : F++V++E++G ∈ T'.Can (k+1))
    (eq : T'.can (k+1) ((F++V++invRev K)++Z)=F++V++E++G)
    (stop : 0<E.length → ∀ P, P <:+ F++V++E++G → P <:+ Z → P.length ≤ G.length)
    (none : ∀ P, P <+: E → P <+: invRev K → P.length=0) :
    QuietPowers T (invRev a) 52 ∧ ClearPower T a := by
  have pa := ha.1.length_pos
  let d := V.length-110*a.length
  obtain ⟨j,A,B,part,sz⟩ := periodic_tail (s:=d)
    (by rw [List.length_append];unfold d;omega) fr pa
  let P := F++A
  let D := F++V++E++G
  have w : D=P++(List.replicate 119 (a.rotate j)).flatten++(B++G) := by
    unfold D P
    rw [List.append_assoc F V E,part]
    simp only [List.append_assoc]
  let H := D.take (P.length+110*a.length)
  have hl : H.length=P.length+110*(a.rotate j).length := by
    unfold H
    rw [List.length_take,w]
    simp only [List.length_append,length_flatten_replicate,List.length_rotate]
    omega
  have fp : P.length=F.length+d := by unfold P;rw [List.length_append,sz]
  have large : (F++V).length ≤ H.length := by
    rw [List.length_append,hl,List.length_rotate];unfold d at fp;omega
  have room : H.length+9*(a.rotate j).length+G.length ≤ D.length := by
    rw [hl,w]
    simp only [List.length_append,length_flatten_replicate]
    omega
  rw [can] at old z v
  have val : Decided.rule227 lb T ((F++V++invRev K)++Z) = D := by
    rw [←near_rule lb odd sel pos can rels];exact eq
  obtain ⟨L,C,R,U,M,Y,pre,suf,prep,shape⟩ := split _ _ old z
  rw [val] at prep
  have ml : ¬ReachesLeft D L H := by
    rintro ⟨J,x,y,h⟩
    exact h.not_ge ((end_limit (by omega) none x (y.trans pre)).trans large)
  have mr : ¬ReachesRight D R G := by
    rintro ⟨J,x,y,h⟩
    exact h.not_ge (stop (by omega) J x (y.trans suf))
  have root := ha.rotate (by omega) j
  have quiet := no_rich_final mix prep lb old z pre suf ml mr shape root w hl room
  exact ⟨terminal_phase (by omega) (terminal_no_long root (TailChart.fixed_strip (by omega) v).1 w quiet),
    clear_of_terminal w quiet⟩

end Burnside253.Paths.WindowTurn
end

-- Burnside253/TerminalTurn
section
-- SPDX-License-Identifier: GPL-3.0-only



namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
open Decided (fixedWords)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {one : 1 ≤ n}
    {F a b c X Y Z L E R A B P U Q D V W : Wd m}


private theorem terminal_amount (lb : 191 ≤ n)
    (fr : Fits (roots (withRoots T) n) (n+27) R)
    (fe : Fits (roots (withRoots T) n) 20 E)
    (hc : Selection.Root T k c) (e : L++E++R=P++U++Q)
    (la : P <+: L) (rb : Q <:+ R) (fu : FracPower c U)
    (front : ∀ ⦃c⦄, c ∈ roots (withRoots T) n → ∀ ⦃X⦄, X <:+ L →
      FracPower c X → FracPower a X)
    (quiet : QuietPowers T a 37)
    (high : 2*(R.length-Q.length)+31*c.length < 2*U.length) :
    U.length+31*c.length ≤ n*c.length+2 ∧
      ∃ X, L=P++X ∧ FracPower c X ∧ FracPower a X ∧ 11*c.length < 2*X.length := by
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
  have xsmall := quiet hit x fx
  have r := fr c hit Y List.infix_append_left fy
  have d := fe c hit E (List.infix_refl _) mid
  have min := Nat.mul_le_mul_right c.length lb
  rw [Nat.add_mul] at r
  rw [←eq,List.length_append,List.length_append,List.length_append] at high
  refine ⟨?_,X,rfl,fx,x,by omega⟩
  rw [List.length_append,List.length_append]
  omega

set_option maxHeartbeats 1800000 in
theorem terminal_turn [Stable T] [ForkActive T] [Splice6 T] (mix : Mix T)
    (lb : 191 ≤ n) (odd : n%2=1)
    (ha : A ∈ fixedWords T) (hb : B ∈ fixedWords T)
    (la : L <+: A) (rb : R <:+ B) (free : FreeMod n T.Rel 10 k E)
    (can : L++E++R ∈ T.Can k)
    (front : ∀ ⦃c⦄, c ∈ roots (withRoots T) n → ∀ ⦃X⦄, X <:+ L →
      FracPower c X → FracPower a X)
    (quiet : QuietPowers T a 37)
    (has : ∃ c, Selection.Root T k c) :
    ∃ M P D X c, Flexible T (by omega) M ∧
      (setData T (withRoots T)).toTower.cls (k+1) M =
        (setData T (withRoots T)).toTower.cls (k+1) (L++E++R) ∧
      P <+: M ∧ L=P++D++X ∧ Sec72.Free (nextRoots T (by omega)).set 10 D ∧
      Selection.Root T k c ∧ FracPower c X ∧ FracPower a X ∧
      (X=[] ∨ 11*c.length < 2*X.length) ∧
      (X=[] ∨ ∃ H W Q, M=P++H++W++Q ∧ Sec72.Free (nextRoots T (by omega)).set 10 H ∧
        FracPower (invRev c) W ∧ 11*c.length ≤ W.length) := by
  have pos : 1 ≤ n := by omega
  by_cases band : Flexible T pos (L++E++R)
  · obtain ⟨c,hc⟩ := has
    refine ⟨_,L,[],[],c,band,rfl,?_,by simp,soft_nil,hc,?_,?_,.inl rfl,.inl rfl⟩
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
  obtain ⟨P,U,Q,c,e,pl,lp,qr,lq,root,fu,hm,over,lp',lq',excess,_,pay⟩ :=
    crossing_credit_full mix lb ha hb la rb can le er band
  obtain ⟨bound,X,ex,fx,ax,paid⟩ := terminal_amount lb r mid root e pl qr fu front quiet pay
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
  have lower : 11*(c.rotate j).length ≤ U.length := by
    have := Nat.mul_le_mul_right (c.rotate j).length lb
    omega
  have ready : Ready T (withRoots T) P U Q (c.rotate j) (invRev V) :=
    ⟨e ▸ can,rt,hm,eq,by omega,room⟩
  obtain ⟨Y,G,Z,hm',P',d₁,d₂,d₃,W,e₁,e₂,e₃,Q',A',B',cut,hp,hq,rfl⟩ := ready.exists_corresponding sel
  have res := cut.hres
  change (setData T (withRoots T)).can k _ = _ at res
  rw [setData_can_of_le T (withRoots T) le_rfl,FreeGroup.invRev_invRev,hx] at res
  refine ⟨M,P',d₁,X,c,flex,by rw [e];exact cls,?_,?_,?_,root,fx,ax,.inr paid,.inr ?_⟩
  · rw [res]
    simp only [List.append_assoc]
    exact List.prefix_append _ _
  · rw [ex,cut.hL]
  · exact soft_side ⟨_,_,_,cut.triD,.inl rfl⟩
  obtain ⟨_,_,_,_,large,fr⟩ := ready.margins sel cut hp hq hm'
  refine ⟨d₃,W,e₃++Q',by rw [res];simp only [List.append_assoc],
    soft_side ⟨_,_,_,cut.triD,.inr (.inr rfl)⟩,?_,?_⟩
  · have f := fracPower_invRev (Sec72.fracPower_infix fr
      (List.infix_append_right.trans List.infix_append_left))
    rw [FreeGroup.invRev_invRev] at f
    have a := fracPower_invRev (S44b.frac_of_rotate j f)
    rwa [FreeGroup.invRev_invRev] at a
  rwa [List.length_rotate] at large

set_option maxHeartbeats 1300000 in
theorem terminal_quiet [Stable T] [ForkActive T] [Splice6 T] (mix : Mix T) (lb : 191 ≤ n) (odd : n%2=1)
    (sel : Selection.UpTo T k) (pos : 0 < k) {K I J : Wd m}
    (ha : NewFree T a) (fixed : Z ∈ fixedWords T) (sub : ten a <:+: Z)
    (quiet : QuietPowers T a 37)
    (fr : FracPower a K) (long : 9*a.length ≤ K.length)
    (mem : F++K++I ∈ fixedWords T) (right : invRev I++J ∈ fixedWords T)
    (bound : ∀ c P Z, F++K=P++[c] → J=invRev [c]++Z → False) :
    ReachesLeft (Decided.rule227 lb T ((F++K++I)++(invRev I++J))) (F++K++I) F := by
  have hn : 1 ≤ n := by omega
  have old := (Decided.fixed_spec227 lb odd sel pos).1
  obtain ⟨L,D₁,D₂,D₃,R,tri,cut,cutR,word⟩ := T.toTower.ih10_step le_rfl
    (old.ih2 mem) (old.ih2 right) bound
  have left : L <+: F++K++I := by
    rw [cut,List.append_assoc];exact List.prefix_append _ _
  have rear : R <:+ invRev I++J := by
    rw [cutR,←List.append_assoc];exact List.suffix_append _ _
  have oldZ := (TailChart.fixed_strip (by omega) fixed).1
  obtain ⟨c,hc,_⟩ := ha.hidden_root hn oldZ sub
  have can : L++D₃++R ∈ T.Can k := by rw [←word];exact T.toTower.can_mem k le_rfl _
  obtain ⟨M,P,D,X,c,band,cls,pM,e,free,root,run,ax,price,tail⟩ :=
    terminal_turn mix lb odd mem right left rear tri.2.2.1 can
      (fun _ hc _ xs rc => left_line hn ha oldZ sub tri.1 fr (by omega) ⟨F,cut⟩ hc xs rc)
      quiet ⟨c,hc⟩
  have free' : Sec72.Free (nextRoots T hn).set 10 D₁ :=
    fun b h => tri.1.2 b h.prim (fun j _ hj => h.fresh j hj)
  have ee (W : Wd m) : Decided.rule227 lb T W = Decided.rule227 lb T (T.can k W) := old.can_ext _
  have agree := (Decided.spec227 lb T M).equal227 (Decided.spec227 lb T (L++D₃++R)) lb odd sel pos cls
  change Decided.rule227 lb T M = Decided.rule227 lb T (L++D₃++R) at agree
  rw [ee,word,←agree]
  exact quiet_terminal lb odd sel pos ha fixed sub quiet fr long mem band pM
    (by rw [cut,e]) free free' root run ax price tail

end Burnside253.Paths.WindowTurn
end

-- Burnside253/TerminalPair
section
-- SPDX-License-Identifier: GPL-3.0-only



namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open Square (Span Bar)
open FreeGroup (invRev)
open Decided (fixedWords)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {T' : TowerFull m n 10 0 ((k+1 : ℕ) : ℕ∞)} {hn : 1 ≤ n}
    {L P Q Z R X D E a b c U V M G F W Y J K I : Wd m}

private theorem terminal_quick [Stable T] [Splice6 T] (mix : Mix T) (lb : 191 ≤ n) (odd : n%2=1)
    (sel : Selection.UpTo T k) (pos : 0 < k)
    (ha : NewFree T a) (fixed : Z ∈ fixedWords T) (sub : ten a <:+: Z)
    (calm : QuietPowers T a 52) (thick : ¬QuietPowers T a 37)
    (fr : FracPower a K) (long : 9*a.length ≤ K.length)
    (fj : FracPower (invRev a) J) (deep : 4*a.length ≤ J.length)
    (mem : F++K++I ∈ fixedWords T) (right : invRev I++(J++U) ∈ fixedWords T)
    (bound : ∀ c P Z, F++K=P++[c] → J++U=invRev [c]++Z → False) :
    ReachesLeft (Decided.rule227 lb T ((F++K++I)++(invRev I++(J++U)))) (F++K++I) F := by
  have small : ¬Opposed T a := by
    rintro ⟨c,X,Y,hc,fx,fy,px,py,_,_,high⟩
    have l := calm ((Selection.root_iff (by omega : 1 ≤ n)).mpr hc) px fx
    have r := calm ((Selection.root_iff (by omega : 1 ≤ n)).mpr (hc.inverse le_rfl)) py (fracPower_invRev fy)
    rw [FreeGroup.invRev_length,FreeGroup.invRev_length] at r
    omega
  have pa := ha.1.length_pos
  have band := opposed_band mix odd lb ha fixed sub small fr (by omega) fj deep mem right bound
  have seen := dense_band lb odd (inferInstance : Splice6 T) sel pos ha fixed sub (fun h => thick (quiet_to37 h)) fr
    (by omega) mem right bound band
  refine ⟨_,seen,?_,?_⟩
  · exact (show F++K.take 1 <+: F++K from ⟨K.drop 1,by rw [List.append_assoc,List.take_append_drop]⟩).trans
      (List.prefix_append _ _)
  rw [List.length_append,List.length_take];omega

set_option maxHeartbeats 1800000 in
theorem terminal_pair [Stable T] [ForkActive T] [Splice6 T] (mix : Mix T) (lb : 191 ≤ n) (odd : n%2=1)
    (sel : Selection.UpTo T k) (pos : 0 < k)
    (can : T'.Can (k+1) = fixedWords T)
    (rels : ∀ j, j ≤ k+1 → T'.Rel j = (setData T (withRoots T)).Rel j)
    (split : PreviousProduct T lb)
    (ha : Selection.Root T' (k+1) a) (hb : Selection.Root T' (k+1) b)
    (lt : a.length < b.length)
    (fr : FracPower a (V++U++E))
    (long : 119*a.length ≤ V.length+U.length+E.length) (wide : 9*a.length ≤ E.length)
    (big : 6*a.length < U.length)
    (old : F++V++U++invRev K ∈ T'.Can (k+1))
    (endp : EndCut T' (F++V++U) E U b K J) :
    U.length ≤ 10*a.length ∧ ¬QuietPowers T a 37 ∧ ClearPower T a := by
  obtain ⟨⟨M,G,Z,pm,sm,fb,z,v,eq,stop⟩,none⟩ := endp
  have fresh : NewFree T a := ⟨ha.prim,ha.red,fun j hj => by rw [←rels j hj];exact ha.fresh j hj⟩
  have pa := ha.prim.length_pos
  have hn : 1≤n := by omega
  obtain ⟨calm,clear⟩ : QuietPowers T (invRev a) 52 ∧ ClearPower T a := by
    rw [List.append_assoc F V U] at old v eq stop
    exact terminal_span mix lb odd sel pos can rels split fresh fr (by rw [List.length_append];omega)
      wide old z v eq stop none
  have back := terminal_reverse z eq
  let I := invRev (F++V++U)
  have vrev : invRev (F++V++U++E++G)=invRev G++invRev E++I := by
    rw [FreeGroup.invRev_append,FreeGroup.invRev_append,←List.append_assoc]
  have xrev : F++V++U++invRev K=invRev I++invRev K := by unfold I;rw [FreeGroup.invRev_invRev]
  have mem := T'.invRev_mem_can le_rfl v
  rw [vrev,can] at mem
  have sub : ten (invRev a) <:+: invRev G++invRev E++I := by
    obtain ⟨j,pre⟩ := S44.rot_pow_prefix (k:=11) pa fr (by simp only [List.length_append];omega)
    obtain ⟨i,f⟩ := List.IsRotated.symm (show List.IsRotated a (a.rotate j) from ⟨j,rfl⟩)
    have sub := rotation_infix (a.rotate j) i 10
    rw [f] at sub
    have h : ten a <:+: F++V++U++E++G :=
      (sub.trans pre.isInfix).trans ⟨F,G,by simp only [List.append_assoc]⟩
    obtain ⟨A,B,e⟩ := h
    refine ⟨invRev B,invRev A,?_⟩
    rw [←vrev,←e]
    simp only [ten,FreeGroup.invRev_append,S41.invRev_pow,List.append_assoc]
  have right := old
  rw [xrev,can] at right
  rw [vrev,xrev,near_rule lb odd sel pos can rels] at back
  have miss := terminal_miss (G:=G) (by omega) none
  have reject : ¬ReachesLeft
      (Decided.rule227 lb T ((invRev G++invRev E++I)++(invRev I++invRev K)))
      (invRev G++invRev E++I) (invRev G) := by
    rw [back,←vrev]
    exact turn_right (stop (by omega))
  have fE := fracPower_invRev (Sec72.fracPower_infix fr List.infix_append_right)
  have wide' : 9*(invRev a).length ≤ (invRev E).length := by
    rwa [FreeGroup.invRev_length,FreeGroup.invRev_length]
  have thick : ¬QuietPowers T (invRev a) 37 := fun quiet =>
    reject (terminal_quiet mix lb odd sel pos (fresh.rev hn) mem sub quiet fE wide' mem right miss)
  have fu := Sec72.fracPower_infix fr (List.infix_append_right.trans List.infix_append_left)
  have gu := Sec72.fracPower_infix fb (List.infix_append_right.trans List.infix_append_left)
  have size : U.length < b.length := by
    by_contra! fits
    have over := (double_read_zero hn ha hb lt.ne fu gu).2.2
    have run := fracPower_invRev (Sec72.fracPower_infix fb
      (show U++M <:+: invRev J++U++M from ⟨invRev J,[],by simp only [List.append_nil,List.append_assoc]⟩))
    rw [FreeGroup.invRev_append] at run
    have fj := cycle_prior run (fracPower_invRev fu) (by rw [FreeGroup.invRev_length,FreeGroup.invRev_length];omega)
      (by rw [FreeGroup.invRev_length];omega)
    rw [FreeGroup.invRev_length] at fj
    have count : 4*(invRev a).length ≤ (M.take b.length).length := by
      rw [List.length_take,FreeGroup.invRev_length];omega
    obtain ⟨A,f⟩ := (List.take_prefix b.length M).trans pm
    rw [←f] at right miss reject
    exact reject (terminal_quick mix lb odd sel pos (fresh.rev hn) mem sub calm thick fE wide' fj count mem right miss)
  refine ⟨?_,?_,clear⟩
  · by_contra! large
    exact size.not_ge (near_size hn ha hb lt fu gu large).1
  intro q
  apply thick
  intro c hc X fa fc
  have root := ((Selection.root_iff hn).mp hc).inverse le_rfl
  have g := fracPower_invRev fa
  rw [FreeGroup.invRev_invRev] at g
  have small := q ((Selection.root_iff hn).mpr root) g (fracPower_invRev fc)
  rwa [FreeGroup.invRev_length,FreeGroup.invRev_length] at small

end Burnside253.Paths.WindowTurn
end
