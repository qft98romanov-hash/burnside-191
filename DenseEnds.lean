module
public import Stage43
public import Stage49

@[expose] public section

-- Burnside253/HushWings
section
-- SPDX-License-Identifier: GPL-3.0-only

namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open Square (Span Bar)
open FreeGroup (invRev)
open Descending (Chain entry live)
variable {m n k i j q u s t l r w N : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {A B L P Q Z R X W D E J K a b c U V H M Y G C S F : Wd m} {I I' : Span}
    {p : ℕ → ℕ} {O : Config m} {g : Cube T (withRoots T) hn N p O} {x : ℕ → Bool}
    {ch : Chain}

namespace HushSpan
variable (h : HushSpan T (g.v x).w P a Q)
include h

theorem wing_left (hit : i ∈ active N x)
    (late : P.length+50*a.length ≤ ((g.v x).s i).start)
    (early : ((g.v x).s i).start < P.length+106*a.length)
    (prev : ∀ j ∈ active N x, j<i → ((g.v x).s j).start ≤ P.length + 30*a.length)
    (wide : 30*p i ≤ ((g.v x).s i).width) :
    ∃ l w s, ClearCopy O (g.v x) (active N x) (i-1) l w s ∧
      P.length < l ∧ l ≤ P.length+45*a.length ∧ l+w ≤ P.length+109*a.length ∧
      ((g.v x).s i).start ≤ l+w+a.length ∧ s+w < (O.s i).start := by
  have pos := h.root.1.length_pos
  have on := (mem_active.mp hit).1
  have ip := on.1
  obtain ⟨u,t,gate,lo,hi⟩ := h.push_left ((g.valid x).bar _ on) wide (by omega) (by omega)
  obtain ⟨v,l,left,low,high,_⟩ := h.gate hn (P.length+40*a.length) (by omega) (by omega)
  have := left.bounds
  have := gate.bounds
  obtain ⟨s,cp⟩ := (g.reach x).clear_copy g.rules (j:=i-1) (c:=l) (w:=u-l)
    (by omega) (by omega) (by
      intro j hj ji
      have := prev j hj (by omega)
      have := h.strip ((g.valid x).bar _ (mem_active.mp hj).1)
      exact ⟨v,left,by omega⟩) (by
      intro j hj ij
      refine ⟨t,by rw [Nat.add_sub_of_le (by omega : l≤u)];exact gate,?_⟩
      rcases (show i ≤ j by omega).eq_or_lt with rfl|lt
      · exact hi
      exact hi.trans ((g.valid x).lt _ _ on (mem_active.mp hj).1 lt).le)
  exact ⟨l,u-l,s,cp,by omega,by omega,by omega,by omega,cp.right i hit (by omega)⟩

theorem wing_right (hit : i ∈ active N x)
    (late : P.length+50*a.length ≤ ((g.v x).s i).start)
    (early : ((g.v x).s i).start < P.length+98*a.length)
    (next : ∀ j ∈ active N x, i<j → P.length + 109*a.length < ((g.v x).s j).start)
    (wide : 30*p i ≤ ((g.v x).s i).width) :
    ∃ l w s, ClearCopy O (g.v x) (active N x) i l w s ∧
      P.length < l ∧ 2*l < 2*((g.v x).s i).start+3*a.length ∧
      P.length+107*a.length ≤ l+w ∧ l+w ≤ P.length+109*a.length ∧
      (O.s i).stop < s := by
  have pos := h.root.1.length_pos
  have on := (mem_active.mp hit).1
  obtain ⟨u,l,gate,lo,hi⟩ := h.push_right ((g.valid x).bar _ on) wide (by omega) (by omega)
  obtain ⟨v,t,right,low,high⟩ := h.endgate hn
  have := right.bounds
  have := gate.bounds
  have st : ((g.v x).s i).start ≤ u := by unfold Span.stop at lo;omega
  obtain ⟨s,cp⟩ := (g.reach x).clear_copy g.rules (j:=i) (c:=l) (w:=v-l)
    (by omega) (by omega) (by
      intro j hj ji
      refine ⟨u,gate,?_⟩
      rcases ji.eq_or_lt with rfl|lt
      · exact lo
      have prev := (mem_active.mp hj).1
      exact (((g.valid x).bar _ prev).order ((g.valid x).bar _ on)
        ((g.valid x).lt _ _ prev on lt)).le.trans lo) (by
      intro j hj ij
      have := next j hj ij
      exact ⟨t,by rw [Nat.add_sub_of_le (by omega : l≤v)];exact right,by omega⟩)
  exact ⟨l,v-l,s,cp,by omega,hi,by omega,by omega,cp.left i hit le_rfl⟩
end HushSpan
end Burnside253.Paths.WindowTurn
end

-- Burnside253/HushModel
section
-- SPDX-License-Identifier: GPL-3.0-only




namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open Square (Span Bar)
open FreeGroup (invRev)
open Descending (Chain entry live)
variable {m n k i j q u s t l r w N : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {A B L P Q Z R X W D E J K a b c U V H M Y G C S F : Wd m} {I I' : Span}
    {p : ℕ → ℕ} {O : Config m} {g : Cube T (withRoots T) hn N p O} {x : ℕ → Bool}
    {ch : Chain}

structure HushModel (g : Cube T (withRoots T) hn N p O) (x : ℕ → Bool)
    (P a Q U M V F : Wd m) : Prop where
  span : HushSpan T (g.v x).w P a Q
  word : O.w=U++M++V
  center : QuietCenter T hn M
  count : (g.unmarkedActive x).card ≤ 2
  early : F.length ≤ P.length+94*a.length
  late : P.length+90*a.length ≤ F.length
  left : ∀ {j l w s}, ClearCopy O (g.v x) (active N x) j l w s →
    P.length < l → l+7*a.length ≤ F.length → F.length ≤ l+w → U.length ≤ s+(F.length-l)
  right : ∀ {j l w s t}, ClearCopy O (g.v x) (active N x) j l w s →
    l ≤ t → P.length < t → t ≤ F.length+6*a.length → t+7*a.length ≤ l+w →
    l+w ≤ P.length+109*a.length → s+(t-l) ≤ U.length+M.length
  prior : ∀ {i}, i ∈ g.unmarkedActive x → i+1 ∈ g.unmarkedActive x →
    U.length < (O.s (i+1)).start+31*p (i+1)
  next : ∀ {i}, i ∈ g.unmarkedActive x → i+1 ∈ g.unmarkedActive x →
    (O.s i).stop < U.length+M.length+31*p i

namespace HushModel
variable (h : HushModel g x P a Q U M V F)
include h

theorem middle :
    ∃ t ∈ active N x, P.length+60*a.length ≤ ((g.v x).s t).start ∧
      ((g.v x).s t).start < P.length+106*a.length := by
  by_contra! bad
  obtain ⟨j,l,w,s,cp,sl,el,sr,er,den⟩ := h.span.bypass bad
  have := h.early
  have := h.late
  have := h.span.root.1.length_pos
  have lo := h.left cp sl (by omega) (by omega)
  rcases den with enough|dense
  · have hi := h.right (t:=F.length+6*a.length) cp (by omega) (by omega) (by omega) (by omega) er
    obtain ⟨X,fr,sub,len⟩ := h.span.pull (u:=6*a.length) cp h.word sl.le er
      (by omega) (by omega) lo hi
    have := h.span.cap h.center fr sub
    omega
  have hi := h.right (t:=F.length+4*a.length) cp (by omega) (by omega) (by omega) (by omega) er
  obtain ⟨X,fr,sub,len⟩ := h.span.pull (u:=4*a.length) cp h.word sl.le er
    (by omega) (by omega) lo hi
  have := h.span.cap_dense dense h.center fr sub
  omega

theorem front (hn' : 191≤n)
    (hit : i ∈ active N x) (other : i+1 ∈ active N x)
    (late : P.length+50*a.length ≤ ((g.v x).s i).start)
    (early : ((g.v x).s i).start < P.length+106*a.length)
    (prev : ∀ j ∈ active N x, j<i → ((g.v x).s j).start ≤ P.length + 30*a.length)
    (rise : 2*((g.v x).s (i+1)).start < 2*((g.v x).s i).start+3*a.length) :
    ((g.v x).s i).start < F.length+2*a.length := by
  have pos := h.span.root.1.length_pos
  have on := (mem_active.mp hit).1
  have on' := (mem_active.mp other).1
  have ord := (g.valid x).lt _ _ on on' (by omega)
  have ind := h.span.unmarked hit (by omega) (by omega)
  have ind' := h.span.unmarked other (by omega) (by omega)
  have lock := h.span.protected_before hit late prev
  obtain ⟨width,_,size⟩ := g.endpoint_estimate (Cube.unmarked_short ind) (.inl lock)
  unfold Cube.w at width
  have big := Nat.mul_le_mul_right (p i) hn'
  have tail := h.next ind ind'
  by_contra! gap
  obtain ⟨l,w,s,cp,sl,el,er,before,cut⟩ := h.span.wing_left hit late early prev (by omega)
  have := h.late
  have lo := h.left cp sl (by omega) (by omega)
  have bar := g.pin_start.bar _ on
  rw [h.word] at bar
  obtain ⟨A,B,C,e,free,_,st,_⟩ := h.center.visible bar (by unfold Span.stop at tail ⊢;omega)
  have eq : O.w=U++A++(B++C++V) := by rw [h.word,e];simp only [List.append_assoc]
  obtain ⟨W,fr,sub,len⟩ := h.span.pull (u:=a.length) cp eq sl.le er
    (by omega) (by omega) lo (by omega)
  have dense := h.span.not_quiet ((g.valid x).bar _ on) (by omega) (by omega) (by omega)
  have := h.span.free_dense (hn:=hn) dense (fun _ hc occ => free _ hc (occ.trans sub)) fr
  omega

theorem rear (hn' : 191≤n)
    (hit : i ∈ active N x) (other : i+1 ∈ active N x)
    (late : P.length+50*a.length ≤ ((g.v x).s i).start)
    (early : ((g.v x).s i).start < F.length+2*a.length)
    (rise : 2*((g.v x).s (i+1)).start < 2*((g.v x).s i).start+3*a.length) : False := by
  have pos := h.span.root.1.length_pos
  have up := h.early
  have on := (mem_active.mp hit).1
  have on' := (mem_active.mp other).1
  have ord := (g.valid x).lt _ _ on on' (by omega)
  have ind := h.span.unmarked hit (by omega) (by omega)
  have ind' := h.span.unmarked other (by omega) (by omega)
  have next := h.span.after h.count hit other (by omega) (by omega)
  have lock := h.span.protected_after other (by omega) next
  obtain ⟨width,_,size⟩ := g.endpoint_estimate (Cube.unmarked_short ind') (.inr lock)
  unfold Cube.w at width
  have big := Nat.mul_le_mul_right (p (i+1)) hn'
  have head := h.prior ind ind'
  obtain ⟨l,w,s,cp,sl,el,sr,er,cut⟩ := h.span.wing_right other (by omega) (by omega) next (by omega)
  have hi := h.right (t:=F.length+6*a.length) cp (by omega) (by omega) (by omega) (by omega) er
  have bar := g.pin_start.bar _ on'
  rw [h.word] at bar
  obtain ⟨A,B,C,e,_,free,_,st⟩ := h.center.visible bar (by unfold Span.stop at cut ⊢;omega)
  have eq : O.w=(U++A++B)++C++V := by rw [h.word,e];simp only [List.append_assoc]
  simp only [e,List.length_append] at hi
  obtain ⟨W,fr,sub,len⟩ := h.span.pull (t:=l) (u:=a.length) cp eq sl.le er le_rfl
    (by omega) (by simp only [List.length_append];omega) (by simp only [List.length_append];omega)
  have dense := h.span.not_quiet ((g.valid x).bar _ on') (by omega) (by omega) (by omega)
  have := h.span.free_dense (hn:=hn) dense (fun _ hc occ => free _ hc (occ.trans sub)) fr
  omega

theorem impossible (hn' : 191 ≤ n) : False := by
  obtain ⟨t,med,low,up⟩ := h.middle
  obtain ⟨i,hit,late,early,prev⟩ := h.span.pick h.count med low up
  have := h.span.root.1.length_pos
  obtain ⟨other,rise⟩ := h.span.jump hit (by omega) (by omega) (h.span.protected_before hit late prev)
  exact h.rear hn' hit other late (h.front hn' hit other late early prev rise) rise

end HushModel
#print axioms HushModel.impossible
end Burnside253.Paths.WindowTurn
end

-- Burnside253/HushReject
section
-- SPDX-License-Identifier: GPL-3.0-only


namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open Square (Span Bar)
open FreeGroup (invRev)
open Descending (Chain entry live)
variable {m n k i j q u s t l r w N : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {A B L P Q Z R X W D E J K a b c U V H M Y G C S F : Wd m} {I I' : Span}
    {p : ℕ → ℕ} {O : Config m} {g : Cube T (withRoots T) hn N p O} {x : ℕ → Bool}
    {ch : Chain}

theorem hush_impossible [Stable T] [Splice6 T]
    (prep : Prepared T hn L E R U M V D)
    (lb : 191 ≤ n) (left : X ∈ Decided.fixedWords T) (right : Z ∈ Decided.fixedWords T)
    (pre : L <+: X) (suf : R <:+ Z)
    (ml : ¬ ReachesLeft D L F) (mr : ¬ ReachesRight D R G)
    (structured : QuietCenter T hn M) (win : CheapInput T hn X Z (U++M++V))
    (ha : NewFree T a)
    (word : D=P++(List.replicate 111 a).flatten++Q)
    (late : P.length+90*a.length ≤ F.length) (early : F.length ≤ P.length+94*a.length)
    (room : F.length+6*a.length+G.length ≤ D.length)
    (calm : ∀ {one : 1≤n} {q I}, Square.Rich (nextRoots T one) D q I →
      P.length < I.start → I.stop < P.length+111*a.length → False) : False := by
  obtain ⟨N,p,O,A,g,ix,orig,h,tg,fw,bw,out⟩ := flex_ends hn prep.output
    (show U.length+V.length ≤ (U++M++V).length by simp only [List.length_append];omega)
  rw [←out] at word ml mr room calm
  have span : HushSpan T (g.v (Incoming.solve A n)).w P a Q :=
    ⟨ha,calm,word,(g.valid _).can⟩
  have count := h.short_count203 ix tg lb left right (prep.left.trans pre) (prep.right.trans suf)
    orig prep.seam (by rw [orig];exact win)
  have ml' : ¬ReachesLeft (g.v (Incoming.solve A n)).w U F := by
    rintro ⟨Y,pre,pf,len⟩
    exact ml ⟨Y,pre,pf.trans prep.left,len⟩
  have mr' : ¬ReachesRight (g.v (Incoming.solve A n)).w V G := by
    rintro ⟨Y,suf,sf,len⟩
    exact mr ⟨Y,suf,sf.trans prep.right,len⟩
  have model : HushModel g (Incoming.solve A n) P a Q U M V F := by
    refine ⟨span,orig,structured,count,early,late,?_,?_,?_,?_⟩
    · intro j l w s cp low limit up
      exact span.left_end h ix tg lb left (prep.left.trans pre) ml' orig cp low limit up early
    · intro j l w s t cp sl el up sr er
      exact span.right_end h ix tg lb right (prep.right.trans suf) mr' orig cp sl el
        (by omega) sr er (by omega)
    · intro i ind ind'
      obtain ⟨⟨on,bit⟩,none⟩ := Cube.mem_unmarkedActive.mp ind
      have on' := (Cube.mem_unmarkedActive.mp ind').1.1
      by_contra! bad
      apply none
      exact g.rich_carried on (h.long_before ix lb left
        ⟨M++V,by rw [orig,List.append_assoc]⟩ (prep.left.trans pre) on on' (by omega) bad bit)
    intro i ind ind'
    obtain ⟨⟨on',bit⟩,none⟩ := Cube.mem_unmarkedActive.mp ind'
    have on := (Cube.mem_unmarkedActive.mp ind).1.1
    by_contra! bad
    have bound := (g.pin_start.bar _ on).bound
    have size : O.w.length=U.length+M.length+V.length := by rw [orig,List.length_append,List.length_append]
    apply none
    exact g.rich_carried on' (Records.long_after (g:=g) ix lb right
      ⟨U++M,orig.symm⟩ (prep.right.trans suf) on' on (by omega) (by omega) bit)
  exact model.impossible lb

#print axioms hush_impossible
end Burnside253.Paths.WindowTurn
end

-- Burnside253/HushDenseEnds
section
-- SPDX-License-Identifier: GPL-3.0-only

namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open Square (Span Bar)
open FreeGroup (invRev)
open Descending (Chain entry live)
variable {m n k i j q u s t l r w N : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {A B L P Q Z R X W D E J K a b c U V H M Y G C S F : Wd m} {I I' : Span}
    {p : ℕ → ℕ} {O : Config m} {g : Cube T (withRoots T) hn N p O} {x : ℕ → Bool}
    {ch : Chain}

namespace HushSpan
variable (h : HushSpan T D P a Q)
include h

theorem dense_gate (one : 1≤n) (dense : ¬QuietPowers T a 20)
    (lo : P.length≤s) (hi : s+a.length≤P.length+111*a.length) :
    ∃ u t, ClearGate (nextRoots T one) D u t ∧ s ≤ u ∧ t ≤ s+a.length := by
  obtain ⟨L,W,R,e,st,w,sub⟩ := word_frame h.word lo
    (show s≤s+a.length by omega) (by rw [length_flatten_replicate];omega)
  have fr := Sec72.fracPower_infix (show FracPower a (List.replicate 111 a).flatten from
    ⟨111,List.infix_refl _⟩) sub
  have gate : ∃ b, Selection.Root T k b ∧ ten b <:+: W := by
    by_contra! bad
    have none : Sec72.Free (nextRoots T one).set 10 W := fun b hb => bad b hb
    have := h.free_dense (hn:=one) dense none fr
    omega
  obtain ⟨b,root,A,B,eq⟩ := gate
  have word : D=L++A++ten b++(B++R) := by
    rw [e,←eq];simp only [List.append_assoc]
  have size := congrArg List.length eq
  simp only [List.length_append] at size
  exact ⟨_,_,ClearGate.ten_block root word,by rw [List.length_append];omega,
    by simp only [List.length_append];omega⟩

theorem dense_no_pair (dense : ¬QuietPowers T a 20)
    (pair : PairClear (nextRoots T hn) D l r (armMark (nextRoots T hn) D l r))
    (lo : P.length < l) (limit : r < P.length + 111*a.length)
    (room : l+6*a.length ≤ r) : False := by
  obtain ⟨s,t,⟨y,cy,ey,ry⟩,low,up⟩ := h.dense_gate (s:=l+2*a.length) hn dense
    (by omega) (by omega)
  obtain ⟨v,w,⟨z,cz,ez,rz⟩,mid,high⟩ := h.dense_gate (s:=l+3*a.length) hn dense
    (by omega) (by omega)
  subst t w
  obtain ⟨f,g,⟨lb,lt,rb,w,cw,rich45,rd⟩,first,last⟩ :=
    pair y z s v cy cz (by omega) (by omega) (by omega) ry rz
  have small := h.reading cw rd
  obtain ⟨b,mb,sb,tb⟩ := rich45 (by omega) (by omega)
  have good := Marks.mem_iff.mp mb
  have rg : Square.Rich (nextRoots T hn) D b.line.p ⟨b.start,b.width⟩ := ordered_rich mb
  have sz : (⟨b.start,b.width⟩ : Span).stop=b.stop := Nat.add_sub_of_le good.run.order
  exact h.calm rg (by simp;omega) (by omega)
end HushSpan

theorem HushSpan.dense_left_end [Stable T] (h : HushSpan T (g.v (Incoming.solve ch n)).w P a Q)
    (dense : ¬QuietPowers T a 20)
    (rec : Records g ch) (ix : Index (nextRoots T hn) N p O)
    (tg : ∀ j, live ch j → (entry ch j).tie = g.priority listCode j)
    (lb : 191 ≤ n) (left : X ∈ Decided.fixedWords T)
    (pre : U <+: X)
    (ml : ¬ ReachesLeft (g.v (Incoming.solve ch n)).w U F)
    (eq : O.w=U++M++V)
    (cp : ClearCopy O (g.v (Incoming.solve ch n)) (active N (Incoming.solve ch n)) j l w s)
    (sl : P.length < l) (el : l+7*a.length ≤ F.length)
    (sr : F.length ≤ l+w) (er : F.length ≤ P.length+96*a.length) :
    U.length ≤ s+(F.length-l) := by
  have pos := h.root.1.length_pos
  have orig : U <+: O.w := ⟨M++V,by rw [eq,List.append_assoc]⟩
  have tip : V <:+ O.w := ⟨U++M,eq.symm⟩
  have size : O.w.length=U.length+M.length+V.length := by rw [eq,List.length_append,List.length_append]
  have := cp.pos
  have := cp.oldPos
  have := cp.oldBound
  have := cp.bound
  by_contra! bad
  by_cases ex : ∃ i ∈ active N (Incoming.solve ch n), i ≤ j
  · obtain ⟨i,on,ij⟩ := ex
    have step := cp.left i on ij
    have pair := rec.copy_pair (l:=l) (r:=F.length) (s:=s) ix tg left pre orig on
      (by unfold Span.stop at step;omega) bad.le (show F.length ≤ (g.v (Incoming.solve ch n)).w.length by omega)
      (fun u hu => cp.at_pos u (by omega))
    exact h.dense_no_pair dense pair (by omega) (by omega) (by omega)
  push Not at ex
  have fst := cp.first ex
  have same := cp.prefix_same ex
  let W := O.w.take (s+w+1)
  have out : W <+: (g.v (Incoming.solve ch n)).w := by
    unfold W
    rw [←same]
    exact List.take_prefix ..
  have len : W.length=s+w+1 := by unfold W;rw [List.length_take];omega
  have ow : W <+: O.w := List.take_prefix ..
  apply ml
  rcases le_total U.length W.length with le|le
  · exact ⟨U,(List.prefix_of_prefix_length_le orig ow le).trans out,List.prefix_refl _,by omega⟩
  exact ⟨W,out,List.prefix_of_prefix_length_le ow orig le,by omega⟩

theorem HushSpan.dense_right_end [Stable T] (h : HushSpan T (g.v (Incoming.solve ch n)).w P a Q)
    (dense : ¬QuietPowers T a 20)
    (rec : Records g ch) (ix : Index (nextRoots T hn) N p O)
    (tg : ∀ j, live ch j → (entry ch j).tie = g.priority listCode j)
    (lb : 191 ≤ n) (right : Z ∈ Decided.fixedWords T)
    (suf : V <:+ Z)
    (mr : ¬ ReachesRight (g.v (Incoming.solve ch n)).w V G)
    (eq : O.w=U++M++V)
    (cp : ClearCopy O (g.v (Incoming.solve ch n)) (active N (Incoming.solve ch n)) j l w s)
    (sl : l ≤ t) (el : P.length < t)
    (sr : t+6*a.length ≤ l+w) (er : l+w ≤ P.length+109*a.length)
    (room : t+G.length ≤ (g.v (Incoming.solve ch n)).w.length) :
    s+(t-l) ≤ U.length+M.length := by
  have pos := h.root.1.length_pos
  have orig : U <+: O.w := ⟨M++V,by rw [eq,List.append_assoc]⟩
  have tip : V <:+ O.w := ⟨U++M,eq.symm⟩
  have size : O.w.length=U.length+M.length+V.length := by rw [eq,List.length_append,List.length_append]
  have := cp.pos
  have := cp.oldPos
  have := cp.oldBound
  have := cp.bound
  by_contra! bad
  by_cases ex : ∃ i ∈ active N (Incoming.solve ch n), j < i
  · obtain ⟨i,on,ji⟩ := ex
    have step := cp.right i on ji
    let u := t
    have ug : l ≤ u := by unfold u;omega
    have uh : u+6*a.length ≤ l+w := by unfold u;omega
    have pair := right_pair (l:=u) (r:=l+w) (s:=s+(u-l)) rec ix tg (by omega) right suf tip on
      (by unfold Span.stop;omega) (by unfold u;omega)
      (show l+w ≤ (g.v (Incoming.solve ch n)).w.length by omega) (by
        intro v hv
        have := cp.at_pos (u-l+v) (by omega)
        rwa [show l+(u-l+v)=u+v by omega,← Nat.add_assoc s] at this)
    exact h.dense_no_pair dense pair (by unfold u;omega) (by omega) uh
  push Not at ex
  have lst := cp.last ex
  have same := cp.suffix_same ex
  let W := O.w.drop (s-1)
  have out : W <:+ (g.v (Incoming.solve ch n)).w := by
    unfold W
    rw [←same]
    exact List.drop_suffix ..
  have len : W.length=O.w.length-(s-1) := List.length_drop
  have ow : W <:+ O.w := List.drop_suffix ..
  apply mr
  rcases le_total V.length W.length with le|le
  · exact ⟨V,(List.suffix_of_suffix_length_le tip ow le).trans out,List.suffix_refl _,by omega⟩
  exact ⟨W,out,List.suffix_of_suffix_length_le ow tip le,by omega⟩
end Burnside253.Paths.WindowTurn
end

-- Burnside253/HushDenseWings
section
-- SPDX-License-Identifier: GPL-3.0-only

namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open Square (Span Bar)
open FreeGroup (invRev)
open Descending (Chain entry live)
variable {m n k i j q u s t l r w N : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {A B L P Q Z R X W D E J K a b c U V H M Y G C S F : Wd m} {I I' : Span}
    {p : ℕ → ℕ} {O : Config m} {g : Cube T (withRoots T) hn N p O} {x : ℕ → Bool}
    {ch : Chain}

namespace HushSpan
variable (h : HushSpan T D P a Q)
include h

theorem dense_push_right (bar : Bar (nextRoots T hn) D q I)
    (big : 30*q ≤ I.width) (lo : P.length < I.start)
    (hi : I.start ≤ P.length+107*a.length) :
    ∃ u t, ClearGate (nextRoots T hn) D u t ∧ I.stop ≤ u ∧
      7*t < 7*I.start+10*a.length := by
  have small := h.strip bar
  obtain ⟨J,b,st,w⟩ := bar.next_power h.word lo (by omega)
  have close := bar.smaller_contact b (by omega)
  unfold Span.contact Span.stop at close
  refine ⟨_,_,ClearGate.part (a:=J.start+2*q) b (by omega) (by unfold Span.stop;omega),?_,?_⟩
  · unfold Span.stop;omega
  omega

omit h in
theorem dense_jump (span : HushSpan T (g.v x).w P a Q)
    (hit : i ∈ active N x) (lo : P.length < ((g.v x).s i).start)
    (hi : ((g.v x).s i).start ≤ P.length+107*a.length)
    (left : g.w (Function.update x (i-1) false) i = g.w x i) :
    i+1 ∈ active N x ∧
      7*((g.v x).s (i+1)).start < 7*((g.v x).s i).start + 10*a.length := by
  obtain ⟨on,bit⟩ := mem_active.mp hit
  have short := span.small hit lo (by omega)
  have len := (g.endpoint_estimate (Cube.mem_shortActive.mpr ⟨⟨on,bit⟩,short⟩) (.inl left)).1
  unfold Cube.w at len
  obtain ⟨u,t,gate,l,r⟩ := span.dense_push_right ((g.valid x).bar _ on) (by omega) lo hi
  by_contra no
  apply short.not_ge
  apply g.two_protected on bit left
  apply held_right on
  intro yes
  exact ⟨u,t,gate,l,by have := mt (fun h => And.intro yes h) no;omega⟩
end HushSpan

namespace HushSpan
variable (h : HushSpan T (g.v x).w P a Q)
include h

theorem dense_wing_left (hit : i ∈ active N x)
    (late : P.length+50*a.length ≤ ((g.v x).s i).start)
    (early : ((g.v x).s i).start < P.length+107*a.length)
    (prev : ∀ j ∈ active N x, j<i → ((g.v x).s j).start ≤ P.length + 30*a.length)
    (wide : 30*p i ≤ ((g.v x).s i).width) :
    ∃ l w s, ClearCopy O (g.v x) (active N x) (i-1) l w s ∧
      P.length < l ∧ l ≤ P.length+45*a.length ∧ l+w ≤ P.length+109*a.length ∧
      ((g.v x).s i).start ≤ l+w+a.length ∧ s+w < (O.s i).start := by
  have pos := h.root.1.length_pos
  have on := (mem_active.mp hit).1
  have ip := on.1
  obtain ⟨u,t,gate,lo,hi⟩ := h.push_left ((g.valid x).bar _ on) wide (by omega) (by omega)
  obtain ⟨v,l,left,low,high,_⟩ := h.gate hn (P.length+40*a.length) (by omega) (by omega)
  have := left.bounds
  have := gate.bounds
  obtain ⟨s,cp⟩ := (g.reach x).clear_copy g.rules (j:=i-1) (c:=l) (w:=u-l)
    (by omega) (by omega) (by
      intro j hj ji
      have := prev j hj (by omega)
      have := h.strip ((g.valid x).bar _ (mem_active.mp hj).1)
      exact ⟨v,left,by omega⟩) (by
      intro j hj ij
      refine ⟨t,by rw [Nat.add_sub_of_le (by omega : l≤u)];exact gate,?_⟩
      rcases (show i ≤ j by omega).eq_or_lt with rfl|lt
      · exact hi
      exact hi.trans ((g.valid x).lt _ _ on (mem_active.mp hj).1 lt).le)
  exact ⟨l,u-l,s,cp,by omega,by omega,by omega,by omega,cp.right i hit (by omega)⟩

theorem dense_wing_right (hit : i ∈ active N x)
    (late : P.length+50*a.length ≤ ((g.v x).s i).start)
    (early : ((g.v x).s i).start < P.length+99*a.length)
    (next : ∀ j ∈ active N x, i<j → P.length + 109*a.length < ((g.v x).s j).start)
    (wide : 30*p i ≤ ((g.v x).s i).width) :
    ∃ l w s, ClearCopy O (g.v x) (active N x) i l w s ∧
      P.length < l ∧ 7*l < 7*((g.v x).s i).start+10*a.length ∧
      P.length+107*a.length ≤ l+w ∧ l+w ≤ P.length+109*a.length ∧
      (O.s i).stop < s := by
  have pos := h.root.1.length_pos
  have on := (mem_active.mp hit).1
  obtain ⟨u,l,gate,lo,hi⟩ := h.dense_push_right ((g.valid x).bar _ on) wide (by omega) (by omega)
  obtain ⟨v,t,right,low,high⟩ := h.endgate hn
  have := right.bounds
  have := gate.bounds
  have st : ((g.v x).s i).start ≤ u := by unfold Span.stop at lo;omega
  obtain ⟨s,cp⟩ := (g.reach x).clear_copy g.rules (j:=i) (c:=l) (w:=v-l)
    (by omega) (by omega) (by
      intro j hj ji
      refine ⟨u,gate,?_⟩
      rcases ji.eq_or_lt with rfl|lt
      · exact lo
      have prev := (mem_active.mp hj).1
      exact (((g.valid x).bar _ prev).order ((g.valid x).bar _ on)
        ((g.valid x).lt _ _ prev on lt)).le.trans lo) (by
      intro j hj ij
      have := next j hj ij
      exact ⟨t,by rw [Nat.add_sub_of_le (by omega : l≤v)];exact right,by omega⟩)
  exact ⟨l,v-l,s,cp,by omega,hi,by omega,by omega,cp.left i hit le_rfl⟩
end HushSpan
end Burnside253.Paths.WindowTurn
end

-- Burnside253/HushDensePick
section
-- SPDX-License-Identifier: GPL-3.0-only

namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open Square (Span Bar)
open FreeGroup (invRev)
open Descending (Chain entry live)
variable {m n k i j q u s t l r w N : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {A B L P Q Z R X W D E J K a b c U V H M Y G C S F : Wd m} {I I' : Span}
    {p : ℕ → ℕ} {O : Config m} {g : Cube T (withRoots T) hn N p O} {x : ℕ → Bool}
    {ch : Chain}

namespace HushSpan
variable (h : HushSpan T (g.v x).w P a Q)

include h

theorem dense_pick (count : (g.unmarkedActive x).card ≤ 2)
    (med : t ∈ active N x)
    (low : P.length+60*a.length ≤ ((g.v x).s t).start)
    (up : ((g.v x).s t).start < P.length+107*a.length) :
    ∃ i, i ∈ active N x ∧ P.length+50*a.length ≤ ((g.v x).s i).start ∧
      ((g.v x).s i).start < P.length+107*a.length ∧
      ∀ j ∈ active N x, j<i → ((g.v x).s j).start ≤ P.length+30*a.length := by
  have pos := h.root.1.length_pos
  have mt := h.unmarked med (by omega) (by omega)
  have order : ∀ j ∈ active N x, j<t → ((g.v x).s j).start < ((g.v x).s t).start :=
    fun j hit lt => (g.valid x).lt _ _ (mem_active.mp hit).1 (mem_active.mp med).1 lt
  by_cases prior : ∃ i ∈ active N x, i<t ∧ P.length+50*a.length ≤ ((g.v x).s i).start
  · obtain ⟨i,hit,lt,lo⟩ := prior
    have := order i hit lt
    refine ⟨i,hit,lo,by omega,?_⟩
    intro j act ji
    by_contra! late
    have := order j act (by omega)
    exact pigeon count (h.unmarked act (by omega) (by omega))
      (h.unmarked hit (by omega) (by omega)) mt ji lt
  have lock : g.w (Function.update x (t-1) false) t = g.w x t := by
    have on := (mem_active.mp med).1
    have p := on.1
    apply held_left on
    intro before
    have small : ((g.v x).s (t-1)).start < P.length+50*a.length :=
      lt_of_not_ge fun ge => prior ⟨_,before,by omega,ge⟩
    obtain ⟨u,v,gate,left,right,_⟩ := h.gate hn (P.length+53*a.length) (by omega) (by omega)
    have := h.strip ((g.valid x).bar _ (mem_active.mp before).1)
    exact ⟨u,v,gate,by omega,by omega⟩
  obtain ⟨after,late⟩ := h.jump med (by omega) (by omega) lock
  have := (g.valid x).lt _ _ (mem_active.mp med).1 (mem_active.mp after).1 (by omega)
  refine ⟨t,med,by omega,up,?_⟩
  intro j hit jt
  by_contra! gt
  have := order _ hit jt
  exact pigeon count (h.unmarked hit (by omega) (by omega)) mt
    (h.unmarked after (by omega) (by omega)) jt (by omega)

end HushSpan

namespace HushSpan
variable (h : HushSpan T (g.v x).w P a Q)
include h

theorem dense_bypass (none : ∀ i ∈ active N x, P.length+60*a.length ≤ ((g.v x).s i).start →
        P.length+107*a.length ≤ ((g.v x).s i).start) :
    ∃ j l w s, ClearCopy O (g.v x) (active N x) j l w s ∧
      P.length < l ∧ l ≤ P.length+70*a.length ∧
      P.length+106*a.length ≤ l+w ∧ l+w ≤ P.length+109*a.length ∧
      (P.length+107*a.length ≤ l+w ∨ ¬ QuietPowers T a 20) := by
  have pos := h.root.1.length_pos
  obtain ⟨f,l,left,low,high,_⟩ := h.gate hn (P.length+64*a.length) (by omega) (by omega)
  have := left.bounds
  let R := (active N x).filter fun i => P.length+60*a.length ≤ ((g.v x).s i).start
  have split : ∃ j u t, ClearGate (nextRoots T hn) (g.v x).w u t ∧
      P.length+106*a.length ≤ u ∧ u ≤ P.length+109*a.length ∧
      (P.length+107*a.length ≤ u ∨ ¬ QuietPowers T a 20) ∧
      (∀ i ∈ active N x, i ≤ j → ((g.v x).s i).stop ≤ f) ∧
      (∀ i ∈ active N x, j<i → t ≤ ((g.v x).s i).start) := by
    by_cases ex : R.Nonempty
    · let i := R.min' ex
      obtain ⟨hit,lim⟩ := Finset.mem_filter.mp (R.min'_mem ex)
      change i ∈ active N x at hit
      have large := none _ hit lim
      have on := (mem_active.mp hit).1
      have ip := on.1
      have early : ∀ j ∈ active N x, j ≤ i-1 → ((g.v x).s j).stop ≤ f := by
        intro j hj ji
        have small : ((g.v x).s j).start < P.length+60*a.length := by
          by_contra! ge
          have le : i ≤ j := R.min'_le _ (Finset.mem_filter.mpr ⟨hj,ge⟩)
          omega
        have := h.strip ((g.valid x).bar _ (mem_active.mp hj).1)
        omega
      have offer : ∃ u t, ClearGate (nextRoots T hn) (g.v x).w u t ∧
          P.length+106*a.length ≤ u ∧ u ≤ P.length+109*a.length ∧
      (P.length+107*a.length ≤ u ∨ ¬ QuietPowers T a 20) ∧ t ≤ ((g.v x).s i).start := by
        by_cases late : P.length+109*a.length < ((g.v x).s i).start
        · obtain ⟨u,t,gate,lo,hi⟩ := h.endgate hn
          have := gate.bounds
          exact ⟨u,t,gate,by omega,by omega,.inl (by omega),by omega⟩
        have lock : g.w (Function.update x (i-1) false) i = g.w x i :=
          held_left on (fun prev => ⟨f,l,left,early _ prev le_rfl,by omega⟩)
        have short := Cube.unmarked_short (h.unmarked hit (by omega) (by omega))
        have big := (g.endpoint_estimate short (.inl lock)).1
        unfold Cube.w at big
        obtain ⟨u,t,gate,lo,hi⟩ := h.push_left ((g.valid x).bar _ on) (by omega)
          (by omega) (by omega)
        have := gate.bounds
        have dense := h.not_quiet ((g.valid x).bar _ on) (by omega) (by omega) (by omega)
        exact ⟨u,t,gate,by omega,by omega,.inr dense,hi⟩
      obtain ⟨u,t,gate,lo,hi,den,ts⟩ := offer
      refine ⟨i-1,u,t,gate,lo,hi,den,early,?_⟩
      intro j hj ij
      rcases (show i ≤ j by omega).eq_or_lt with rfl|lt
      · exact ts
      exact ts.trans ((g.valid x).lt _ _ on (mem_active.mp hj).1 lt).le
    obtain ⟨u,t,gate,lo,hi⟩ := h.endgate hn
    have := gate.bounds
    refine ⟨N,u,t,gate,by omega,by omega,.inl (by omega),?_,?_⟩
    · intro i hit _
      have small : ((g.v x).s i).start < P.length+60*a.length :=
        lt_of_not_ge fun ge => ex ⟨i,Finset.mem_filter.mpr ⟨hit,ge⟩⟩
      have := h.strip ((g.valid x).bar _ (mem_active.mp hit).1)
      omega
    intro i hit lt
    exact (lt.not_ge (mem_active.mp hit).1.2).elim
  obtain ⟨j,u,t,gate,lo,hi,den,early,late⟩ := split
  have := gate.bounds
  obtain ⟨s,cp⟩ := (g.reach x).clear_copy g.rules (j:=j) (c:=l) (w:=u-l)
    (by omega) (by omega) (fun i hit ij => ⟨f,left,early i hit ij⟩)
    (fun i hit ji => ⟨t,by rw [Nat.add_sub_of_le (by omega : l≤u)];exact gate,late i hit ji⟩)
  refine ⟨j,l,u-l,s,cp,by omega,by omega,by omega,by omega,?_⟩
  rwa [Nat.add_sub_of_le (by omega : l ≤ u)]
end HushSpan
end Burnside253.Paths.WindowTurn
end

-- Burnside253/HushDenseModel
section
-- SPDX-License-Identifier: GPL-3.0-only

namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open Square (Span Bar)
open FreeGroup (invRev)
open Descending (Chain entry live)
variable {m n k i j q u s t l r w N : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {A B L P Q Z R X W D E J K a b c U V H M Y G C S F : Wd m} {I I' : Span}
    {p : ℕ → ℕ} {O : Config m} {g : Cube T (withRoots T) hn N p O} {x : ℕ → Bool}
    {ch : Chain}

structure HushDenseModel (g : Cube T (withRoots T) hn N p O) (x : ℕ → Bool)
    (P a Q U M V F : Wd m) : Prop where
  span : HushSpan T (g.v x).w P a Q
  word : O.w=U++M++V
  center : QuietCenter T hn M
  count : (g.unmarkedActive x).card ≤ 2
  dense : ¬QuietPowers T a 20
  early : 7*F.length ≤ 7*P.length+666*a.length
  late : P.length+90*a.length ≤ F.length
  left : ∀ {j l w s}, ClearCopy O (g.v x) (active N x) j l w s →
    P.length < l → l+7*a.length ≤ F.length → F.length ≤ l+w → U.length ≤ s+(F.length-l)
  right : ∀ {j l w s t}, ClearCopy O (g.v x) (active N x) j l w s →
    l ≤ t → P.length < t → 7*t ≤ 7*F.length+41*a.length → t+6*a.length ≤ l+w →
    l+w ≤ P.length+109*a.length → s+(t-l) ≤ U.length+M.length
  prior : ∀ {i}, i ∈ g.unmarkedActive x → i+1 ∈ g.unmarkedActive x →
    U.length < (O.s (i+1)).start+31*p (i+1)
  next : ∀ {i}, i ∈ g.unmarkedActive x → i+1 ∈ g.unmarkedActive x →
    (O.s i).stop < U.length+M.length+31*p i

namespace HushDenseModel
variable (h : HushDenseModel g x P a Q U M V F)
include h

theorem middle :
    ∃ t ∈ active N x, P.length+60*a.length ≤ ((g.v x).s t).start ∧
      ((g.v x).s t).start < P.length+107*a.length := by
  by_contra! bad
  obtain ⟨j,l,w,s,cp,sl,el,sr,er,den⟩ := h.span.dense_bypass bad
  have := h.early
  have := h.late
  have := h.span.root.1.length_pos
  have lo := h.left cp sl (by omega) (by omega)
  have hi := h.right (t:=F.length+4*a.length) cp (by omega) (by omega) (by omega) (by omega) er
  obtain ⟨X,fr,sub,len⟩ := h.span.pull (u:=4*a.length) cp h.word sl.le er
    (by omega) (by omega) lo hi
  have := h.span.cap_dense h.dense h.center fr sub
  omega

theorem front (hn' : 191 ≤ n)
    (hit : i ∈ active N x) (other : i+1 ∈ active N x)
    (late : P.length+50*a.length ≤ ((g.v x).s i).start)
    (early : ((g.v x).s i).start < P.length+107*a.length)
    (prev : ∀ j ∈ active N x, j<i → ((g.v x).s j).start ≤ P.length + 30*a.length)
    (rise : 7*((g.v x).s (i+1)).start < 7*((g.v x).s i).start+10*a.length) :
    ((g.v x).s i).start < F.length+2*a.length := by
  have pos := h.span.root.1.length_pos
  have on := (mem_active.mp hit).1
  have on' := (mem_active.mp other).1
  have ord := (g.valid x).lt _ _ on on' (by omega)
  have ind := h.span.unmarked hit (by omega) (by omega)
  have ind' := h.span.unmarked other (by omega) (by omega)
  have lock := h.span.protected_before hit late prev
  obtain ⟨width,_,size⟩ := g.endpoint_estimate (Cube.unmarked_short ind) (.inl lock)
  unfold Cube.w at width
  have big := Nat.mul_le_mul_right (p i) hn'
  have tail := h.next ind ind'
  by_contra! gap
  obtain ⟨l,w,s,cp,sl,el,er,before,cut⟩ := h.span.dense_wing_left hit late early prev (by omega)
  have := h.late
  have lo := h.left cp sl (by omega) (by omega)
  have bar := g.pin_start.bar _ on
  rw [h.word] at bar
  obtain ⟨A,B,C,e,free,_,st,_⟩ := h.center.visible bar (by unfold Span.stop at tail ⊢;omega)
  have eq : O.w=U++A++(B++C++V) := by rw [h.word,e];simp only [List.append_assoc]
  obtain ⟨W,fr,sub,len⟩ := h.span.pull (u:=a.length) cp eq sl.le er
    (by omega) (by omega) lo (by omega)
  have dense := h.span.not_quiet ((g.valid x).bar _ on) (by omega) (by omega) (by omega)
  have := h.span.free_dense (hn:=hn) dense (fun _ hc occ => free _ hc (occ.trans sub)) fr
  omega

theorem rear (hn' : 191 ≤ n)
    (hit : i ∈ active N x) (other : i+1 ∈ active N x)
    (late : P.length+50*a.length ≤ ((g.v x).s i).start)
    (early : ((g.v x).s i).start < F.length+2*a.length)
    (rise : 7*((g.v x).s (i+1)).start < 7*((g.v x).s i).start+10*a.length) : False := by
  have pos := h.span.root.1.length_pos
  have up := h.early
  have on := (mem_active.mp hit).1
  have on' := (mem_active.mp other).1
  have ord := (g.valid x).lt _ _ on on' (by omega)
  have ind := h.span.unmarked hit (by omega) (by omega)
  have ind' := h.span.unmarked other (by omega) (by omega)
  have next := h.span.after h.count hit other (by omega) (by omega)
  have lock := h.span.protected_after other (by omega) next
  obtain ⟨width,_,size⟩ := g.endpoint_estimate (Cube.unmarked_short ind') (.inr lock)
  unfold Cube.w at width
  have big := Nat.mul_le_mul_right (p (i+1)) hn'
  have head := h.prior ind ind'
  obtain ⟨l,w,s,cp,sl,el,sr,er,cut⟩ := h.span.dense_wing_right other (by omega) (by omega) next (by omega)
  have hi := h.right (t:=l+a.length) cp (by omega) (by omega) (by omega) (by omega) er
  have bar := g.pin_start.bar _ on'
  rw [h.word] at bar
  obtain ⟨A,B,C,e,_,free,_,st⟩ := h.center.visible bar (by unfold Span.stop at cut ⊢;omega)
  have eq : O.w=(U++A++B)++C++V := by rw [h.word,e];simp only [List.append_assoc]
  simp only [e,List.length_append] at hi
  obtain ⟨W,fr,sub,len⟩ := h.span.pull (t:=l) (u:=a.length) cp eq sl.le er le_rfl
    (by omega) (by simp only [List.length_append];omega) (by simp only [List.length_append];omega)
  have dense := h.span.not_quiet ((g.valid x).bar _ on') (by omega) (by omega) (by omega)
  have := h.span.free_dense (hn:=hn) dense (fun _ hc occ => free _ hc (occ.trans sub)) fr
  omega

theorem impossible (hn' : 191 ≤ n) : False := by
  obtain ⟨t,med,low,up⟩ := h.middle
  obtain ⟨i,hit,late,early,prev⟩ := h.span.dense_pick h.count med low up
  have := h.span.root.1.length_pos
  obtain ⟨other,rise⟩ := h.span.dense_jump hit (by omega) (by omega) (h.span.protected_before hit late prev)
  exact h.rear hn' hit other late (h.front hn' hit other late early prev rise) rise

end HushDenseModel
#print axioms HushDenseModel.impossible
end Burnside253.Paths.WindowTurn
end

-- Burnside253/HushDense
section
-- SPDX-License-Identifier: GPL-3.0-only

namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open Square (Span Bar)
open FreeGroup (invRev)
open Descending (Chain entry live)
variable {m n k i j q u s t l r w N : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {A B L P Q Z R X W D E J K a b c U V H M Y G C S F : Wd m} {I I' : Span}
    {p : ℕ → ℕ} {O : Config m} {g : Cube T (withRoots T) hn N p O} {x : ℕ → Bool}
    {ch : Chain}

theorem hush_dense [Stable T] [Splice6 T]
    (prep : Prepared T hn L E R U M V D)
    (lb : 191 ≤ n) (left : X ∈ Decided.fixedWords T) (right : Z ∈ Decided.fixedWords T)
    (pre : L <+: X) (suf : R <:+ Z)
    (ml : ¬ ReachesLeft D L F) (mr : ¬ ReachesRight D R G)
    (structured : QuietCenter T hn M) (win : CheapInput T hn X Z (U++M++V))
    (ha : NewFree T a)
    (word : D=P++(List.replicate 111 a).flatten++Q)
    (late : P.length+90*a.length ≤ F.length) (early : 7*F.length ≤ 7*P.length+666*a.length)
    (room : 7*F.length+41*a.length+7*G.length ≤ 7*D.length)
    (calm : ∀ {one : 1≤n} {q I}, Square.Rich (nextRoots T one) D q I →
      P.length < I.start → I.stop < P.length+111*a.length → False)
    (thick : ¬QuietPowers T a 37) : False := by
  have dense : ¬QuietPowers T a 20 := by
    intro quiet
    apply thick
    intro b hb W fw fb
    have := quiet hb fw fb
    omega
  obtain ⟨N,p,O,A,g,ix,orig,h,tg,fw,bw,out⟩ := flex_ends hn prep.output
    (show U.length+V.length ≤ (U++M++V).length by simp only [List.length_append];omega)
  rw [←out] at word ml mr room calm
  have span : HushSpan T (g.v (Incoming.solve A n)).w P a Q :=
    ⟨ha,calm,word,(g.valid _).can⟩
  have count := h.short_count203 ix tg lb left right (prep.left.trans pre) (prep.right.trans suf)
    orig prep.seam (by rw [orig];exact win)
  have ml' : ¬ReachesLeft (g.v (Incoming.solve A n)).w U F := by
    rintro ⟨Y,pre,pf,len⟩
    exact ml ⟨Y,pre,pf.trans prep.left,len⟩
  have mr' : ¬ReachesRight (g.v (Incoming.solve A n)).w V G := by
    rintro ⟨Y,suf,sf,len⟩
    exact mr ⟨Y,suf,sf.trans prep.right,len⟩
  have model : HushDenseModel g (Incoming.solve A n) P a Q U M V F := by
    refine ⟨span,orig,structured,count,dense,early,late,?_,?_,?_,?_⟩
    · intro j l w s cp low limit up
      exact span.dense_left_end dense h ix tg lb left (prep.left.trans pre) ml' orig cp low limit up (by omega)
    · intro j l w s t cp sl el up sr er
      exact span.dense_right_end dense h ix tg lb right (prep.right.trans suf) mr' orig cp sl el sr er (by omega)
    · intro i ind ind'
      obtain ⟨⟨on,bit⟩,none⟩ := Cube.mem_unmarkedActive.mp ind
      have on' := (Cube.mem_unmarkedActive.mp ind').1.1
      by_contra! bad
      apply none
      exact g.rich_carried on (h.long_before ix lb left
        ⟨M++V,by rw [orig,List.append_assoc]⟩ (prep.left.trans pre) on on' (by omega) bad bit)
    intro i ind ind'
    obtain ⟨⟨on',bit⟩,none⟩ := Cube.mem_unmarkedActive.mp ind'
    have on := (Cube.mem_unmarkedActive.mp ind).1.1
    by_contra! bad
    have bound := (g.pin_start.bar _ on).bound
    have size : O.w.length=U.length+M.length+V.length := by rw [orig,List.length_append,List.length_append]
    apply none
    exact g.rich_carried on' (Records.long_after (g:=g) ix lb right
      ⟨U++M,orig.symm⟩ (prep.right.trans suf) on' on (by omega) (by omega) bit)
  exact model.impossible lb

#print axioms hush_dense
end Burnside253.Paths.WindowTurn
end
