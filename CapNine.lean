module
public import Stage45

@[expose] public section

-- Burnside253/FinalAtlas
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! The retained phases form an interval with a common index shift. -/
namespace Burnside253.Paths.Track.Orbit
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Square (Span Bar Rich Label span)
variable {m n k N l v d q r i j : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {F : Roots (Fin m × Bool)} {L R a Z W : Wd m} {X : Config m} {p : ℕ → ℕ}
    {I J K : Span}

namespace Atlas
variable {ix : Index F N p X} (atlas : Atlas ix l v)
include atlas

theorem ends_exact (found : ∃ i, Site F p X N l v i) :
    ∃ t u r, StrictShift X p N l v t u r ∧
      (∀ i, Site F p X N l v i ↔ t ≤ i ∧ i ≤ u) ∧
      ∀ i, t < i → i < u → Essential F X.w (p i) (X.s i) := by
  obtain ⟨t,u,st,su,sites,core⟩ := atlas.interval found
  have pos := atlas.loop.pos
  have first := st.2.1
  have last := su.2.1
  have lo : (X.s t).start ≤ l+v := by
    by_contra! gt
    obtain ⟨i,si,e,_,_⟩ := atlas.prev st gt
    have := (ix.le_start st.1 si.1).mp ((sites _).mp si).1
    omega
  have hi : l+10*v ≤ (X.s u).stop+v := by
    by_contra! gt
    obtain ⟨i,si,e,_,_⟩ := atlas.next su gt
    have := (ix.le_start si.1 su.1).mp ((sites _).mp si).2
    omega
  have inside (j) (inRange : t ≤ j ∧ j ≤ u) : InsideTen X N l v j := by
    have h := (sites _).mpr inRange
    exact ⟨h.1,h.2.1⟩
  have start : StrictSites X N l v t u :=
    ⟨⟨st.1,first⟩,⟨su.1,last⟩,inside,lo,hi⟩
  have top := atlas.loop.short _ _ (ix.rich45 st.1) (by omega)
  obtain ⟨b,sb,bs,bw,bp⟩ := atlas.next st (by omega)
  have tb : t < b := by
    by_contra! le
    have := (ix.le_start sb.1 st.1).mp le
    omega
  have bu := ((sites _).mp sb).2
  have base := first.1
  have late := (ix.le_start sb.1 su.1).mp bu
  obtain ⟨c,sc,us,uw,up⟩ := atlas.prev su (by omega)
  obtain ⟨tc,cu⟩ := (sites _).mp sc
  let r := b-t
  have valid (j) (a : t ≤ j) (d : j ≤ u) := (sites j).mpr ⟨a,d⟩
  have fwd (j) (a : t ≤ j) (d : j ≤ c) :
      ∃ z, b ≤ z ∧ z ≤ u ∧ (X.s z).start = (X.s j).start+v := by
    have sj := valid j a (by omega)
    have en := ix.le_stop sj.1 sc.1 d
    have cap : (X.s j).stop+v < l+10*v := by
      have := last.2
      unfold Span.stop at en this ⊢
      omega
    obtain ⟨z,sz,e,_,_⟩ := atlas.next sj cap
    have := (ix.le_start st.1 sj.1).mp a
    exact ⟨z,(ix.le_start sb.1 sz.1).mpr (by omega),((sites _).mp sz).2,e⟩
  have back (z) (a : b ≤ z) (d : z ≤ u) :
      ∃ j, t ≤ j ∧ j ≤ c ∧ (X.s z).start = (X.s j).start+v := by
    have sz := valid z (by omega) d
    have := (ix.le_start sb.1 sz.1).mp a
    obtain ⟨j,sj,e,_,_⟩ := atlas.prev sz (by omega)
    have := (ix.le_start sz.1 su.1).mp d
    exact ⟨j,((sites _).mp sj).1,(ix.le_start sj.1 sc.1).mpr (by omega),e⟩
  have move (j) (a : t ≤ j) (d : j ≤ c) : b ≤ j+r ∧ j+r ≤ u ∧
      (X.s (j+r)).start = (X.s j).start+v :=
    shift_indices (f:=fun t => (X.s t).start) tb.le cu
      (fun x y l r l' r' => ix.le_start (valid _ l r).1 (valid _ l' r').1)
      bs fwd back a d
  have endp : c+r = u := by
    obtain ⟨l,r,e⟩ := move c tc le_rfl
    exact le_antisymm r ((ix.le_start su.1 (valid _ (by omega) r).1).mpr (us.trans e.symm).le)
  have size : t+r = b := Nat.add_sub_of_le tb.le
  refine ⟨t,u,r,⟨start,by omega,by omega,?_,?_,?_⟩,sites,core⟩
  · intro j a d
    obtain ⟨l,e,s⟩ := move j a (by omega)
    have sj := valid j a (by omega)
    have sh := valid (j+r) (by omega) e
    have z := sj.2.1.1
    obtain ⟨i,si,eq,w,p⟩ := atlas.prev sh (by omega)
    have ij := (ix.le_start si.1 sj.1).mpr (by omega)
    have ji := (ix.le_start sj.1 si.1).mpr (by omega)
    obtain rfl : i=j := le_antisymm ij ji
    exact ⟨s,w,p⟩
  · intro j a d cap
    obtain ⟨z,sz,e,_,_⟩ := atlas.next (valid _ a d) cap
    have zu := (ix.le_start sz.1 su.1).mp ((sites _).mp sz).2
    have := (ix.le_start (valid _ a d).1 sc.1).mpr (by omega)
    omega
  intro j a d
  have sj := valid j a (by omega)
  have cmp := (ix.strict sj.1 sb.1 (by omega)).1
  by_contra! bad
  obtain ⟨i,si,e,_,_⟩ := atlas.prev sj bad
  have := (ix.le_start st.1 si.1).mp ((sites _).mp si).1
  omega

theorem outside_essential {t u : ℕ}
    (all : ∀ j, Site F p X N l v j ↔ t ≤ j ∧ j ≤ u)
    (hi : On N i) (ex : i < t ∨ u < i) : Essential F X.w (p i) (X.s i) := by
  obtain ⟨z,m,e,q,required|other⟩ := atlas.chosen.picked _ hi
  · rw [e,q]
    rcases required with full|⟨low,low'⟩
    · exact .inl full
    exact merge (Anchors.left_iff.mp (.inr low)) (Anchors.right_iff.mp (.inr low'))
  have := (all i).mp ⟨hi,by rw [e];exact other.2.1,by rw [e,q];exact other.2.2⟩
  omega

end Atlas
end Burnside253.Paths.Track.Orbit

namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k i j q p : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {A B L P Q Z R X W D E J K a b c U V H M Y G C S F : Wd m} {I I' : Span}

variable {N t : ℕ} {O : Config m} {v : ℕ → ℕ}

def HeavyFinal (T : TowerFull m n 10 0 (k : ℕ∞)) (hn : 1 ≤ n)
    (W : Wd m) (l p u : ℕ) : Prop :=
  ∀ q I, Square.Rich (nextRoots T hn) W q I → l < I.start → I.stop < l+119*p → q ≤ u

theorem heavy_final (ri : Square.Rich (nextRoots T hn) D q I) (l : P.length < I.start)
    (h : I.stop < P.length+119*a.length) :
    ∃ u J, Square.Rich (nextRoots T hn) D u J ∧ P.length < J.start ∧
      J.stop < P.length+119*a.length ∧ HeavyFinal T hn D P.length a.length u := by
  classical
  let S (r : ℕ) := ∃ J, Square.Rich (nextRoots T hn) D r J ∧ P.length < J.start ∧
    J.stop < P.length+119*a.length
  let d := Nat.findGreatest S D.length
  have upper : HeavyFinal T hn D P.length a.length d := by
    intro r J rj lo hi
    have b := (LetterBlock.bar rj).bound
    have m := rj.width
    unfold Span.stop at b
    by_contra! lt
    exact Nat.findGreatest_is_greatest (P:=S) lt (by omega) ⟨J,rj,lo,hi⟩
  have pos := (LetterBlock.bar ri).pos.trans_le (upper _ _ ri l h)
  obtain ⟨J,rj,lo,hi⟩ : S d := Nat.findGreatest_of_ne_zero (P:=S) (n:=D.length) rfl pos.ne'
  exact ⟨_,_,rj,lo,hi,upper⟩

theorem final_short (ha : NewFree T a)
    (word : D=P++(List.replicate 119 a).flatten++Q)
    (ri : Square.Rich (nextRoots T hn) D q I)
    (low : P.length < I.start)
    (high : I.stop < P.length+119*a.length) : I.width < a.length+q := by
  obtain ⟨x,⟨c,hc,j,rfl⟩,rfl,r,_⟩ := ri
  have short := fresh_clip hn hc ha word
    (show FracPower a (List.replicate 119 a).flatten from ⟨119,List.infix_refl _⟩)
    r.toReads (by rw [length_flatten_replicate];unfold Span.stop at high ⊢;omega)
  rw [length_flatten_replicate] at short
  change I.width < a.length+c.length
  unfold Span.stop at short high
  omega

theorem final_slide
    (word : D=P++(List.replicate 119 a).flatten++Q) :
    LetterBlock D D P.length (P.length+a.length) (119*a.length-a.length) :=
  Index.block_shift (O:=⟨D,fun _ => ⟨0,0⟩⟩) word (by decide)

theorem slide_final_before (word : D=P++(List.replicate 119 a).flatten++Q)
    (late : P.length+90*a.length ≤ F.length)
    (rich45 : Square.Rich (nextRoots T hn) D q I) (short : I.width < a.length+q)
    (l : P.length < I.start) (h : I.stop < P.length+119*a.length) :
    ∃ J, Square.Rich (nextRoots T hn) D q J ∧ J.width < a.length+q ∧
      P.length < J.start ∧ J.start ≤ F.length := by
  suffices aux : ∀ d : ℕ, I.start ≤ d →
      ∃ J, Square.Rich (nextRoots T hn) D q J ∧ J.width < a.length+q ∧
        P.length < J.start ∧ J.start ≤ F.length by exact aux _ le_rfl
  intro d sz
  induction d generalizing I with
  | zero => omega
  | succ d ih =>
    have wide := rich45.width
    by_cases yes : I.start ≤ F.length
    · exact ⟨I,rich45,short,l,yes⟩
    let J : Span := ⟨I.start-a.length,I.width⟩
    have hit : Square.Rich (nextRoots T hn) D q J :=
      (final_slide word).symm.rich45 rich45 (by omega) (by omega) (by simp only [J];omega) rfl
    exact ih hit short (by simp only [J];omega)
      (by unfold Span.stop at h; simp only [Span.stop,J];omega) (by simp only [J];omega)

theorem align_final (word : D=P++(List.replicate 119 a).flatten++Q)
    (late : P.length+90*a.length ≤ F.length) (early : F.length ≤ P.length+110*a.length)
    (rich45 : Square.Rich (nextRoots T hn) D q I) (short : I.width < a.length+q)
    (l : P.length < I.start) (h : I.stop < P.length+119*a.length) :
    ∃ J, Square.Rich (nextRoots T hn) D q J ∧ J.width < a.length+q ∧
      P.length+3*a.length ≤ J.start ∧ J.start ≤ F.length ∧
      F.length < J.start+a.length := by
  obtain ⟨Z,rZ,sh,b,u⟩ := slide_final_before word late rich45 short l h
  suffices aux : ∀ (d : ℕ) (B : Span), Square.Rich (nextRoots T hn) D q B →
      B.width < a.length+q → P.length < B.start → B.start ≤ F.length → F.length-B.start ≤ d →
      ∃ J, Square.Rich (nextRoots T hn) D q J ∧ J.width < a.length+q ∧
        P.length+3*a.length ≤ J.start ∧ J.start ≤ F.length ∧
        F.length < J.start+a.length by exact aux _ Z rZ sh b u le_rfl
  intro d
  induction d with
  | zero =>
    intro B rb small _ x y
    have := (LetterBlock.bar rb).pos
    have := rb.width
    exact ⟨B,rb,small,by omega,x,by omega⟩
  | succ d ih =>
    intro B rb small low under sz
    have wide := rb.width
    by_cases yes : F.length < B.start+a.length
    · exact ⟨B,rb,small,by omega,under,yes⟩
    let J : Span := ⟨B.start+a.length,B.width⟩
    have hit : Square.Rich (nextRoots T hn) D q J :=
      (final_slide word).rich45 rb low (by unfold Span.stop;omega) (by simp only [J];omega) rfl
    exact ih J hit small (by simp only [J];omega) (by simp only [J];omega) (by simp only [J];omega)
end Burnside253.Paths.WindowTurn
end

-- Burnside253/FinalPad
section
-- SPDX-License-Identifier: GPL-3.0-only

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k N K t i j u a b c r s : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p v v' : ℕ → ℕ} {O Y Y' : Config m} {A C C' : Chain}
    {g : Cube T (withRoots T) one N p O} {l : Cube T (withRoots T) one K v Y}
    {l' : Cube T (withRoots T) one K v' Y'}
    {L E R U M V F G X Z W P Q : Wd m}
open Square (Bar Span Rich)
variable {B D : Wd m} {I J : Span} {q : ℕ}
theorem final_prev
    (il : Index (nextRoots T one) K v Y)
    (word : Y.w=P++(List.replicate 119 W).flatten++Q)
    (best : HeavyFinal T one Y.w P.length W.length (v t))
    (site : On K t)
    (short : (Y.s t).width < W.length+v t)
    (lo : P.length+109*W.length < (Y.s t).start)
    (hi : (Y.s t).start ≤ P.length+110*W.length) :
    ∃ d, On K d ∧ (Y.s d).start+W.length=(Y.s t).start ∧
      (Y.s d).width=(Y.s t).width ∧ v d=v t := by
  have ri := il.rich45 site
  have wide := ri.width
  let J : Span := ⟨(Y.s t).start-W.length,(Y.s t).width⟩
  let B : Span := ⟨(Y.s t).start-2*W.length,(Y.s t).width⟩
  have rj : Rich (nextRoots T one) Y.w (v t) J :=
    (final_slide word).symm.rich45 ri (by omega) (by unfold Span.stop;omega)
      (by simp only [J];omega) rfl
  have rb : Rich (nextRoots T one) Y.w (v t) B :=
    (final_slide word).symm.rich45 rj (by simp only [J];omega)
      (by simp only [J,Span.stop];omega) (by simp only [B,J];omega) rfl
  let l := P.length+105*W.length
  have it : Orbit.inner l W.length J := by simp only [Orbit.inner,l,J,Span.stop];omega
  have top := Orbit.top rj it (fun z H rh ht => best _ _ rh
    (by have := ht.1;unfold l at this;omega) (by have := ht.2;unfold l at this;omega))
  have pad : Orbit.OpenAt (nextRoots T one) Y.w l W.length J :=
    ⟨⟨_,_,rb,by simp only [l,B];omega,by simp only [B,J];omega⟩,
      ⟨_,_,ri,by simp only [J];omega,by unfold l Span.stop;omega⟩⟩
  obtain ⟨d,on,ed,pd⟩ := il.essential rj (top.core rj it pad)
  exact ⟨d,on,by rw [ed];simp only [J];omega,by rw [ed],pd⟩

theorem final_left
    (il : Index (nextRoots T one) K v Y)
    (word : Y.w=P++(List.replicate 119 W).flatten++Q)
    (best : HeavyFinal T one Y.w P.length W.length (v t))
    (atlas : Orbit.Atlas il B.length W.length)
    (all : ∀ j, Orbit.Site (nextRoots T one) v Y K B.length W.length j ↔ t ≤ j ∧ j ≤ u)
    (ss : StrictShift Y v K B.length W.length t u 1)
    (dist : B.length=P.length+109*W.length)
    (short : (Y.s t).width < W.length+v t) :
    On K (t-1) ∧ (Y.s (t-1)).start+W.length=(Y.s t).start ∧
      (Y.s (t-1)).width=(Y.s t).width ∧ v (t-1)=v t := by
  have site := ss.first.1
  have lo := ss.first.2.1
  have hi := ss.lo
  have wide := il.width_lower site
  obtain ⟨d,on,st,wd,per⟩ := final_prev il word best site short (by omega) (by omega)
  have dt : d<t := by
    by_contra! le
    have := (il.le_start site on).mp le
    omega
  suffices t=d+1 by
    rw [show t-1=d by omega]; exact ⟨on,st,wd,per⟩
  by_contra bad
  have at1 : On K (d+1) := ⟨by omega,by have := site.2;omega⟩
  have post := (ss.range (t+1) ⟨by omega,ss.room⟩).1
  obtain ⟨s1,w1,_⟩ := ss.move _ le_rfl ss.room
  have x := (il.strict on at1 (by omega)).1
  obtain ⟨y,z⟩ := il.strict at1 site (by omega)
  have core := atlas.outside_essential all at1 (.inl (by omega))
  let H : Span := ⟨(Y.s (d+1)).start+W.length,(Y.s (d+1)).width⟩
  let slide := final_slide word
  have g := il.rich45 at1
  have last : (Y.s (d+1)).stop<P.length+(119*W.length-W.length) := by
    unfold Span.stop at z ⊢; omega
  have first : P.length < (Y.s (d+1)).start := by omega
  have sh : (Y.s (d+1)).start+(P.length+W.length) = H.start+P.length :=
    by simp only [H];omega
  have rh := slide.rich45 g first last sh rfl
  have eh : Essential (nextRoots T one) Y.w (v (d+1)) H := by
    rcases core with full|low
    · exact .inl (slide.marked full first last sh rfl)
    right
    intro v J bar rich45
    refine ⟨slide.low_left first last sh rfl g (fun _ _ b r => (low _ _ b r).1)
      ⟨_,_,il.rich45 site,by omega,by simp only [H];omega⟩ _ _ bar rich45,
      slide.low_right first last sh rfl g (fun _ _ b r => (low _ _ b r).2)
      ⟨_,_,il.rich45 post,by simp only [H];omega,by unfold Span.stop;omega⟩ _ _ bar rich45⟩
  obtain ⟨j,hj,ej,_⟩ := il.essential rh eh
  have aj := (il.le_start hj site).mp
  have bj := (il.le_start post hj).mp
  rw [ej] at aj bj
  simp only [H] at aj bj
  rcases le_or_gt j t with l|r
  · have := aj l;omega
  have := bj r;omega

theorem Records.final_left_block
    (hl : Records l C) (tl : ∀ j, live C j → (entry C j).tie = l.priority listCode j)
    (il : Index (nextRoots T one) K v Y)
    (word : Y.w=P++(List.replicate 119 W).flatten++Q)
    (best : HeavyFinal T one Y.w P.length W.length (v t))
    (atlas : Orbit.Atlas il B.length W.length)
    (all : ∀ j, Orbit.Site (nextRoots T one) v Y K B.length W.length j ↔ t ≤ j ∧ j ≤ u)
    (ss : StrictShift Y v K B.length W.length t u 1)
    (dist : B.length=P.length+109*W.length)
    (short : (Y.s t).width < W.length+v t) :
    Incoming.Repeated C (t-1) u 1 := by
  obtain ⟨on,st,wd,p⟩ := final_left il word best atlas all ss dist short
  have lo := ss.first.2.1
  have hi := ss.lo
  have wide := il.width_lower ss.first.1
  have inside (j : ℕ) (low : t-1 ≤ j) (high : j ≤ u) :
      On K j ∧ P.length<(Y.s j).start ∧ (Y.s j).stop<P.length+119*W.length := by
    rcases low.eq_or_lt with rfl|lt
    · exact ⟨on,by omega,by unfold Span.stop;omega⟩
    obtain ⟨oj,f,b⟩ := ss.range j ⟨by omega,high⟩
    exact ⟨oj,by omega,by omega⟩
  have move (j : ℕ) (low : t-1 ≤ j) (high : j+1 ≤ u) :
      (Y.s (j+1)).start=(Y.s j).start+W.length ∧ v (j+1)=v j := by
    rcases low.eq_or_lt with rfl|lt
    · rw [Nat.sub_add_cancel (by have := ss.first.1.1;omega : 1≤t)]
      exact ⟨st.symm,p.symm⟩
    exact ⟨(ss.move j (by omega) high).1,(ss.move j (by omega) high).2.2⟩
  refine ⟨on.1,by omega,?_,?_⟩
  · intro j a b
    rw [hl.period _ (hl.isOn.mpr (inside _ (by omega) b).1),
      hl.period _ (hl.isOn.mpr (inside j a (by omega)).1),(move j a b).2]
  intro j a b
  have eq : j-1+1 = j := by omega
  symm
  rw [← eq]
  apply hl.three_entry (q:=119) word _ tl
  intro d hd
  have m := inside (j-1+d) (by omega) (by omega)
  have z := inside (j-1+d+1) (by omega) (by omega)
  have mov := move (j-1+d) (by omega) (by omega)
  exact ⟨m.1,z.1,m.2.1,z.2.2,mov.1,mov.2.symm⟩

end Burnside253.Paths.Track
end

-- Burnside253/FinalFence
section
-- SPDX-License-Identifier: GPL-3.0-only

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k N K t i j u a b c r s : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p v v' : ℕ → ℕ} {O Y Y' : Config m} {A C C' : Chain}
    {g : Cube T (withRoots T) one N p O} {l : Cube T (withRoots T) one K v Y}
    {l' : Cube T (withRoots T) one K v' Y'}
    {L E R U M V F G X Z W P Q : Wd m}
open Square (Bar Span Rich)
variable {B D : Wd m} {I J : Span} {q : ℕ}

/-- The copy of a run ending across the boundary only needs its
left blocker. We extend it freely to the right in the given word. -/
theorem final_clip (bar : Bar (nextRoots T one) D q I)
    (word : D=P++ten W++Q) (lo : P.length<I.start)
    (hi : P.length+10*W.length ≤ I.stop+W.length)
    (length : I.start+W.length+35*q ≤ P.length+10*W.length) :
    ∃ J, Bar (nextRoots T one) D q J ∧ J.start=I.start+W.length ∧
      P.length+10*W.length ≤ J.stop := by
  obtain ⟨_,x,cx,px,run⟩ := bar
  obtain ⟨y,cy,py,align⟩ := (nextRoots T one).translate cx 0 W.length
  have phase (u : ℕ) : y.letter (u+W.length) = x.letter u := by
    simpa only [Nat.zero_add,Nat.add_comm W.length] using align u
  have copy (u : ℕ) (l : P.length ≤ u) (h : u+W.length < P.length+10*W.length) :
      D[u]?=D[u+W.length]? := by
    have eq := block_letter (q:=10) (z:=u-P.length) word (by omega)
    rwa [show P.length+(u-P.length)=u by omega,
      show P.length+(u-P.length+W.length)=u+W.length by omega] at eq
  have read : Reads D y (I.start+W.length) (P.length+10*W.length) := by
    refine ⟨by omega,by rw [word,ten,List.length_append,List.length_append,
      length_flatten_replicate];omega,?_⟩
    intro j hj he
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show W.length ≤ j by omega)
    rw [Nat.add_comm W.length u,←copy u (by omega) (by omega),phase]
    exact run.at_pos _ (by omega) (by omega)
  obtain ⟨e,le,r⟩ := Geometry.extend_right read (by
    intro j hj
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show W.length ≤ j by omega)
    rw [Nat.add_comm W.length u,←copy u (by omega) (by omega),phase]
    exact run.left u (by omega))
  let J : Span := ⟨I.start+W.length,e-(I.start+W.length)⟩
  have eq : J.stop=e := by simp only [J,Span.stop];omega
  exact ⟨J,Bar.of_long (by simp only [J];omega) cy (py.trans px)
    (by rw [eq];exact r),rfl,by omega⟩

theorem Records.final_gap (hl : Records l C)
    (h : Bar (nextRoots T one) Y.w q J)
    (left : On K i) (right : On K (i+1))
    (before : (Y.s i).stop ≤ J.start+2*q)
    (after : J.start+22*q ≤ (Y.s (i+1)).start)
    (wide : 22*q ≤ J.width) : Descending.silent C i true := by
  have bound := h.bound
  obtain ⟨_,x,⟨c,hc,r,rfl⟩,rfl,run⟩ := h
  change (Y.s i).stop ≤ J.start+2*c.length at before
  change J.start+22*c.length ≤ (Y.s (i+1)).start at after
  change 22*c.length ≤ J.width at wide
  obtain ⟨L,H,R,e,le,sz,_⟩ := word_frame (i:=J.start+2*c.length) (j:=J.start+22*c.length)
    (show Y.w=[]++Y.w++[] by simp) (by simp) (by omega)
    (by simp only [List.length_nil];unfold Span.stop at bound;omega)
  have fr : FracPower c H := by
    apply (frac_iff hc.prim L H R).mpr
    refine ⟨r,?_⟩
    rw [← e]
    refine ⟨by omega,by unfold Span.stop at bound;omega,?_⟩
    intro t lo hi
    exact run.at_pos _ (by omega) (by unfold Span.stop;omega)
  obtain ⟨j,pr⟩ := S44.rot_pow_prefix (k:=20) hc.prim.length_pos fr (by omega)
  have eq : (List.replicate 20 (c.rotate j)).flatten = H := pr.eq_of_length
    (by rw [length_flatten_replicate,List.length_rotate];omega)
  let b := c.rotate j
  have hb := hc.rotate one le_rfl j
  have pair : Y.w=L++ten b++[]++ten b++R := by
    rw [e,←eq,show 20=10+10 by decide,flatten_replicate_add]
    simp only [b,ten,List.append_nil,List.append_assoc]
  exact (hl.silent_pair left right pair hb hb (by omega) (by
    simp only [b,List.length_append,List.length_nil,ten,length_flatten_replicate,List.length_rotate]
    omega)).1

theorem Records.final_visit (hl : Records l C) (il : Index (nextRoots T one) K v Y)
    (best : HeavyFinal T one Y.w P.length W.length q)
    (h : Bar (nextRoots T one) Y.w q J)
    (wide : J.start+35*q ≤ P.length+119*W.length) (endp : P.length+119*W.length ≤ J.stop)
    (first : On K u) (low : P.length<(Y.s u).start) (before : (Y.s u).start<J.start)
    (last : On K s) (after : J.stop≤(Y.s s).stop)
    (sound : ∀ i, u ≤ i → i < s → ¬ Descending.silent C i true) :
    ∃ j, On K j ∧ u<j ∧ Y.s j=J ∧ v j=q := by
  have reach : J.start ≤ (Y.s s).start := by
    by_contra! lt
    have := (il.bar last).order h lt
    omega
  let goal := fun j => On K j ∧ J.start ≤ (Y.s j).start
  have ok : ∃ j, goal j := ⟨s,last,reach⟩
  let j := Nat.find ok
  obtain ⟨hj,ge⟩ : goal j := Nat.find_spec ok
  have js : j ≤ s := Nat.find_min' ok ⟨last,reach⟩
  have uj : u<j := by
    by_contra! le
    have := (il.le_start hj first).mp le
    omega
  rcases ge.eq_or_lt with eq|gt
  · obtain ⟨span,per⟩ := (il.bar hj).inject h eq.symm
    exact ⟨j,hj,uj,span,per⟩
  have i : On K (j-1) := ⟨by have := first.1;omega,by have := hj.2;omega⟩
  have ix : (Y.s (j-1)).start<J.start := by
    by_contra! no
    exact Nat.find_min ok (show j-1 < j by omega) ⟨i,no⟩
  have a := ((il.bar i).contact h ix).2
  have b := (h.contact (il.bar hj) gt).1
  unfold Span.contact at a b
  have sz := best _ _ (il.rich45 i)
    (low.trans_le ((il.le_start first i).mp (by omega))) (by omega)
  have m := (il.bar i).smaller_contact h ix
  unfold Span.contact at m
  have eq : j-1+1=j := by omega
  exact (sound (j-1) (by omega) (by omega)
    (hl.final_gap h i (by rwa [eq]) (by omega) (by rw [eq];omega)
      (by unfold Span.stop at endp;omega))).elim

set_option maxHeartbeats 1000000 in
theorem final_neighbor
    (il : Index (nextRoots T one) K v Y)
    (word : Y.w=P++(List.replicate 119 W).flatten++Q)
    (atlas : Orbit.Atlas il B.length W.length)
    (all : ∀ j, Orbit.Site (nextRoots T one) v Y K B.length W.length j ↔ t ≤ j ∧ j ≤ u)
    (ss : StrictShift Y v K B.length W.length t u 1)
    (dist : B.length=P.length+109*W.length)
    (prev : t+1≤u)
    (endp : (Y.s u).start+W.length+35*v u ≤ P.length+119*W.length)
    (hj : On K j) (after : u<j)
    (step : (Y.s j).start=(Y.s u).start+W.length)
    (same : v j=v u) : j=u+1 := by
  by_contra bad
  have on := ss.last.1
  have left := ss.last.2.1
  have before := (ss.range (u-1) ⟨by omega,by omega⟩).1
  have s1 := (ss.move (u-1) (by omega) (by omega)).1
  rw [Nat.sub_add_cancel (by omega : 1≤u)] at s1
  have mid : On K (u+1) := ⟨by omega,by have := hj.2;omega⟩
  have core := atlas.outside_essential all mid (.inr (by omega))
  have start := (il.strict on mid (by omega)).1
  have stop := (il.strict mid hj (by omega)).1
  have limit := ((il.bar mid).contact (il.bar hj) stop).2
  unfold Span.contact at limit
  let H : Span := ⟨(Y.s (u+1)).start-W.length,(Y.s (u+1)).width⟩
  have hi : H.start<(Y.s u).start := by simp only [H];omega
  have lo : (Y.s (u-1)).start<H.start := by simp only [H];omega
  have width : (Y.s (u+1)).width = H.width := rfl
  have lite : P.length+W.length < (Y.s (u+1)).start := by omega
  have tight : (Y.s (u+1)).stop < P.length+W.length+(119*W.length-W.length) := by omega
  have shift : (Y.s (u+1)).start+P.length=H.start+(P.length+W.length) :=
    by simp only [H];omega
  have pre := ss.first.2.1
  have low := ((ss.range (u-1) ⟨by omega,by omega⟩).2.1)
  have old := il.rich45 mid
  let block := final_slide word
  have rh := block.symm.rich45 old lite tight shift width
  have eh : Essential (nextRoots T one) Y.w (v (u+1)) H := by
    rcases core with full|small
    · exact .inl (block.symm.marked full lite tight shift width)
    right
    intro r I bar ri
    refine ⟨block.symm.low_left lite tight shift width old (fun _ _ b g => (small _ _ b g).1)
      ⟨_,_,il.rich45 before,by omega,lo⟩ _ _ bar ri,?_⟩
    intro gt
    rcases lt_or_ge I.start (Y.s u).start with inner|outside
    · have cap := (bar.contact (il.bar on) inner).2
      unfold Span.contact at cap
      let M : Span := ⟨I.start+W.length,I.width⟩
      have copy := block.rich45 (J:=M) ri (by omega) (by omega) (by simp only [M];omega) rfl
      have cost := (small _ _ (LetterBlock.bar copy) copy).2 (by simp only [M];omega)
      unfold Span.contact Span.stop at cost ⊢
      simp only [M] at cost
      omega
    have cost := (small _ _ (il.bar hj) (il.rich45 hj)).2 stop
    unfold Span.contact Span.stop at cost ⊢
    omega
  obtain ⟨i,oi,eq,_⟩ := il.essential rh eh
  have a := (il.le_start oi before).mp
  have b := (il.le_start on oi).mp
  rw [eq] at a b
  rcases le_or_gt i (u-1) with l|r
  · have := a l;omega
  have := b (by omega)
  omega

end Burnside253.Paths.Track
end

-- Burnside253/FinalMirror
section
-- SPDX-License-Identifier: GPL-3.0-only

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k N K t i j u a b c r s : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p v v' : ℕ → ℕ} {O Y Y' : Config m} {A C C' : Chain}
    {g : Cube T (withRoots T) one N p O} {l : Cube T (withRoots T) one K v Y}
    {l' : Cube T (withRoots T) one K v' Y'}
    {L E R U M V F G X Z W P Q : Wd m}
open Square (Bar Span Rich)
variable {B D : Wd m} {I J : Span} {q : ℕ}

/-- Only the first period of the last mark enters the three-vertex
identity. In particular the far endpoint may be outside the power. -/
theorem Records.final_entry (hl : Records l C)
    (tl : ∀ j, live C j → (entry C j).tie = l.priority listCode j)
    (word : Y.w=B++ten W++Q)
    (geom : ∀ d : ℕ, d ≤ 2 → On K (j+d) ∧ On K (j+d+1) ∧
      B.length ≤ (Y.s (j+d)).start ∧ (Y.s (j+d+1)).start+v (j+d) ≤ B.length+10*W.length ∧
      (Y.s (j+d+1)).start=(Y.s (j+d)).start+W.length ∧ v (j+d)=v (j+d+1)) :
    entry C (j+1) = entry C (j+1+1) := by
  obtain ⟨a₁,a₂,_,_,_,per⟩ := geom 1 (by decide)
  apply hl.entry_of_data hl a₁ a₂ per _ tl tl
  have result := l.three_data l (i:=j) (i':=j+1)
    (z:=T.toTower.cls k (B++W++invRev B))
  apply result _ listCode
  intro d hd
  obtain ⟨a,b,start,room,step,p⟩ := geom d hd
  rw [show j+1+d=j+d+1 by omega]
  refine ⟨a,b,?_⟩
  let z := (Y.s (j+d)).start-B.length
  exact Y.vertex_period T (q:=10) (j:=j+d) (r:=1) (z:=z) word
    (by unfold z;omega) (by unfold z;omega) p (by unfold z;omega)

theorem Records.final_reflect (hl : Records l C) (hl' : Records l' C')
    (base : Reflected K v v' Y Y') (on : On K i) :
    Incoming.atSite C i false = Incoming.atSite C' (K+1-i) true := by
  have mir := hl.reflect_mirror hl' (fun _ h => l.reflected_at l' base h)
  have next (d : Bool) :
      (entry C (Descending.next i d)).p =
      (entry C' (Descending.next (K+1-i) (!d))).p :=
    (mir.periods _).trans (by rw [mir.order _ (hl.isOn.mpr on)];cases d <;> rfl)
  have f : (Incoming.paySite C i false).F =
      (Incoming.paySite C' (K+1-i) true).F := by
    funext x y z
    exact mir.pay_words (hl.isOn.mpr on) false x y z
  have same : Incoming.paySite C i false = Incoming.paySite C' (K+1-i) true := by
    have p : (Incoming.paySite C i false).p = (Incoming.paySite C' (K+1-i) true).p :=
      mir.periods _
    have q : (Incoming.paySite C i false).q = (Incoming.paySite C' (K+1-i) true).q :=
      next false
    cases eq : Incoming.paySite C i false
    cases eq' : Incoming.paySite C' (K+1-i) true
    simp only [eq,eq'] at f p q
    congr
  unfold Incoming.atSite
  rw [same,Bool.not_false,next true] <;> rfl

set_option maxHeartbeats 800000 in
theorem Records.final_cell (hl : Records l C) (hl' : Records l' C')
    (tl : ∀ j, live C j → (entry C j).tie = l.priority listCode j)
    (base : Reflected K v v' Y Y')
    (word : Y.w=B++ten W++Q)
    (ss : StrictShift Y v K B.length W.length t u 1)
    (back : t+2 ≤ u)
    (on : On K (u+1))
    (step : (Y.s (u+1)).start=(Y.s u).start+W.length)
    (last : (Y.s u).start+W.length+v u ≤ B.length+10*W.length)
    (same : v (u+1)=v u) :
    Incoming.atSite C' (K+1-u+1) true = Incoming.atSite C' (K+1-u) true := by
  have here := ss.last.1
  have old := (ss.range (u-1) ⟨by omega,by omega⟩).1
  have pos : 2 ≤ u := by omega
  have entryEq : entry C (u-1)=entry C u := by
    have cut := hl.final_entry tl word (j:=u-2)
    rw [show u-2+1=u-1 by omega,show u-1+1=u by omega] at cut
    apply cut
    intro d hd
    let i := u-2+d
    have m := ss.range i ⟨by unfold i;omega,by unfold i;omega⟩
    refine ⟨m.1,?_,m.2.1.le,?_⟩
    · rcases (show i≤u by unfold i;omega).eq_or_lt with e|lt
      · change On K (i+1)
        rwa [e]
      exact (ss.range (i+1) ⟨by unfold i;omega,lt⟩).1
    change (Y.s (i+1)).start+v i ≤ _ ∧ _ ∧ _
    rcases (show i≤u by unfold i;omega).eq_or_lt with e|lt
    · unfold i at e ⊢
      rw [show u-2+d=u by omega]
      exact ⟨by omega,step,same.symm⟩
    obtain ⟨tr,_,p⟩ := ss.move i (by unfold i;omega) lt
    have a := ss.range (i+1) ⟨by unfold i;omega,lt⟩
    have w := (l.pin_start.bar _ a.1).large
    have endp := a.2.2
    unfold Span.stop at endp
    exact ⟨by omega,tr,p.symm⟩
  have period (d : Bool) : (entry C (Descending.next (u-1) d)).p =
      (entry C (Descending.next u d)).p := by
    cases d
    · change (entry C (u-1-1)).p = (entry C (u-1)).p
      have hi := (ss.range (u-1-1) ⟨by omega,by omega⟩).1
      have p := (ss.move (u-1-1) (by omega) (by omega)).2.2
      rw [show u-1-1+1=u-1 by omega] at p
      rw [hl.period _ (hl.isOn.mpr hi),hl.period _ (hl.isOn.mpr old),p]
    change (entry C (u-1+1)).p = (entry C (u+1)).p
    rw [show u-1+1=u by omega,hl.period _ (hl.isOn.mpr here),hl.period _ (hl.isOn.mpr on),same]
  have cells : Incoming.atSite C (u-1) false = Incoming.atSite C u false := by
    unfold Incoming.atSite
    rw [Incoming.payment_same entryEq period,period]
  have e := (hl.final_reflect hl' base old).symm.trans
    (cells.trans (hl.final_reflect hl' base here))
  rwa [show K+1-(u-1)=K+1-u+1 by have := here.2;omega] at e

def FinalBoundary (T : TowerFull m n 10 0 (k : ℕ∞)) (one : 1≤n)
    (Y : Config m) (v : ℕ → ℕ) (K : ℕ) (C : Chain) (a w : ℕ) : Prop :=
  ∀ s, On K s →
    (∀ {d I}, Bar (nextRoots T one) Y.w d I →
      21*d ≤ I.width → w+21*d ≤ I.stop → (Y.s s).start ≤ I.start) →
    (∀ i, s ≤ i → i < a → ¬ Descending.silent C i true) →
    Incoming.atSite C (a+1) true = Incoming.atSite C a true

set_option maxHeartbeats 1000000 in
theorem Records.final_boundary (hl : Records l C) (hl' : Records l' C')
    (tl : ∀ j, live C j → (entry C j).tie = l.priority listCode j)
    (base : Reflected K v v' Y Y')
    (il : Index (nextRoots T one) K v Y)
    (word : Y.w=P++(List.replicate 119 W).flatten++Q)
    (eq : Y.w=B++ten W++Q)
    (best : HeavyFinal T one Y.w P.length W.length (v u))
    (atlas : Orbit.Atlas il B.length W.length)
    (all : ∀ j, Orbit.Site (nextRoots T one) v Y K B.length W.length j ↔ t ≤ j ∧ j ≤ u)
    (ss : StrictShift Y v K B.length W.length t u 1)
    (dist : B.length=P.length+109*W.length)
    (prev : t+2≤u)
    (room : B.length+10*W.length+G.length≤Y.w.length)
    (after : (Y.s u).stop < B.length+9*W.length+21*v u)
    (wide : 56*v u < (Y.s u).width) :
    FinalBoundary T one Y' v' K C' (K+1-u) G.length := by
  intro s on before loud
  have here := ss.last.1
  have top := ss.hi
  have lo := ss.last.2.1
  have endp : (Y.s u).start+W.length+35*v u ≤ B.length+10*W.length := by
    unfold Span.stop at after;omega
  obtain ⟨J,bar,start,last⟩ := final_clip (il.bar here) eq lo top endp
  have mir : Bar (nextRoots T one) Y'.w (v u) (J.reflect Y.w.length) := by
    rw [base.word]
    exact bar.mirror (D:=withRoots T) rfl
  have bound := bar.bound
  have width : 35*v u ≤ J.width := by unfold Span.stop at last;omega
  have early := before mir (by rw [Span.width_reflect];omega)
    (by rw [Span.end_refl bound];omega)
  have rev := on.reverse
  have mark := base.start rev
  rw [show K+1-(K+1-s)=s by have := on.2;omega] at mark
  have past : J.stop ≤ (Y.s (K+1-s)).stop := by
    rw [mark] at early
    change Y.w.length-(Y.s (K+1-s)).stop ≤ Y.w.length-J.stop at early
    omega
  have length : 0 < W.length := by have := (il.bar here).pos;omega
  obtain ⟨j,oj,uj,span,per⟩ := hl.final_visit il best bar (by omega) (by omega)
    here (by omega) (by omega) rev past (by
      intro i a b
      have l1 : On K i := ⟨by have := here.1;omega,by have := rev.2;omega⟩
      have l2 : On K (i+1) := ⟨by omega,by have := rev.2;omega⟩
      exact (hl.reflect_loud hl' base l1 l2).mp (loud _ (by omega) (by have := l2.2;omega)))
  have move : (Y.s j).start=(Y.s u).start+W.length := by rw [span,start]
  obtain rfl := final_neighbor il word atlas all ss dist (by omega) (by omega) oj uj move per
  exact hl.final_cell hl' tl base eq ss prev oj move (by omega) per

end Burnside253.Paths.Track
end

-- Burnside253/FinalClock
section
-- SPDX-License-Identifier: GPL-3.0-only

namespace Burnside253.Incoming.PrefixMatch
open Descending Adaptive
open Paths.Track.Records (Trimmed)
open Paths (zero)
variable {A B C : Chain} {n : ℤ} {i j t u a b c r d : ℕ}
    {R : ℕ → ℕ → Prop}

private theorem rename_final (x : State) (liveA : live A i) {k : ℕ} {s : Bool}
    (go : (atSite A i true).calc.Continues n (phase (atSite A i true) k) s) :
    (atSite (relabel A x) i true).calc.Continues n
      (phase (atSite (relabel A x) i true) k) (swap (x i) s) := by
  have mir := relabel_mirror A x
  have liveX := (mir.places i).mpr liveA
  have phase' := (mirror_clock mir liveX true k).1
  unfold Site.Continues
  rw [phase',mirror_pass mir liveX,mirror_pass mir liveX]
  simp only [swap_swap,swap_none,id_eq]
  cases bit : x (next i true)
  · exact go
  · exact Ne.symm go


variable (pref : PrefixMatch A B u) (end' : EndTest A B n u)
include pref end'

private theorem run_final (x : State) {k : ℕ} {s : Bool}
    (diff : request n (walk A i true) k s ≠ request n (walk B i true) k s)
    (lo : 0 < i) (stop : i+d ≤ u+1) (hr : 0 < r) (space : 2*r ≤ d)
    (mode : 3*r ≤ d ∨ k = 0)
    (per : ∀ j, j+r < d → atSite (relabel A x) (i+(j+r)) true =
      atSite (relabel A x) (i+j) true) (good : Valid A n) : False := by
  let T := fun j => atSite (relabel A x) (i+j) true
  have visit (j : ℕ) (hj : j < d) : ∃ z,
      request n (walk A (i+j) true) (idx T k j) z ≠
      request n (walk B (i+j) true) (idx T k j) z := by
    induction j with
    | zero => exact ⟨s,diff⟩
    | succ j ih =>
      obtain ⟨v,ne⟩ := ih (by omega)
      have lt : i+j < u := by omega
      have liveA := pref.liveA (by omega : 0 < i+j) lt.le
      have liveX := ((relabel_mirror A x).places _).mpr liveA
      have clock : tick (T j) = tick (atSite A (i+j) true) :=
        (mirror_clock (relabel_mirror A x) liveX true 0).2
      rw [walk_eq liveA,walk_eq (pref.liveB (by omega) lt.le),←pref.cell lt] at ne
      rw [request,request] at ne
      split at ne
      · exact (ne rfl).elim
      · rw [idx,clock,← Nat.add_assoc]
        exact ⟨_,ne⟩
  have linked : Linked T r := by
    intro j _
    change (entry (relabel A x) (next (i+j) true)).p =
      (entry (relabel A x) (i+(j+1))).p ∧
      (entry (relabel A x) (next (i+(j+1)) false)).p = (entry (relabel A x) (i+j)).p
    simp [next,← Nat.add_assoc]
  have alive (j : ℕ) (hj : j < d) := pref.liveA (by omega : 0 < i+j) (by omega)
  have tables (j : ℕ) (hj : j < d) : (T j).t.Good n :=
    pay_good (good.relabel x).toGood (((relabel_mirror A x).places _).mpr (alive j (by omega))) true
  suffices cont : ∀ j, j < d → ∃ b, (T j).calc.Continues n (phase (T j) (idx T k j)) b from by
    rcases mode with big|rfl
    · exact no_three (J:=idx T k) hr (fun j hj => per j (by omega)) linked (fun _ _ => rfl)
        (fun j hj => tables _ (by omega)) (fun j hj => cont _ (by omega))
    · exact no_two hr (fun j hj => per j (by omega)) linked (fun j hj => tables _ (by omega))
        (fun j hj => cont _ (by omega))
  intro j hj
  obtain ⟨v,ne⟩ := visit j hj
  refine ⟨_,rename_final x (alive j hj) (k:=idx T k j) (s:=v) ?_⟩
  have le : i+j ≤ u := by omega
  rcases le.eq_or_lt with eq|lt
  · rw [eq] at ne ⊢
    exact end' _ _ ne
  rw [walk_eq (alive j hj),walk_eq (pref.liveB (by omega) lt.le),←pref.cell lt] at ne
  intro same
  change (atSite A (i+j) true).calc.pass _ _ _ false =
    (atSite A (i+j) true).calc.pass _ _ _ true at same
  rw [request,request,ite_eq_left same,ite_eq_left same] at ne
  exact ne rfl


variable (fixed : ZeroTest B n) (head : HeadChange A n i) (lo : 0 < i)
    (p : Paired (relabel A (solve A n)) C R) (ord : OrderedPairs R)
    (full : ∀ j, i ≤ j → j ≤ u+1 → ∃ t, R j t)
    (sound : ∀ j, i ≤ j → j < u+1 → ¬ silent A j true)
include p ord full sound

include fixed head lo

theorem limit_final (v : Valid A n) (pay : PaidBlock (relabel A (solve A n)) C R)
    (start : i ≤ t) (hit : R t a)
    (last : R b c) (stop : b ≤ u+1) (per : Repeated C a (a+3*r) r)
    (unit : r=1)
    (extra : i<t → atSite C (a+1) true = atSite C a true) :
    c < a+3*r := by
  by_contra! short
  have hr := per.pos
  have eq := range_closed p ord full sound start hit last stop (by omega)
  have a0 := (p.places _ _ hit).2.1
  obtain start|early := start.eq_or_lt
  swap
  · obtain ⟨q,hq⟩ := full (t-1) (by omega) (by omega)
    have before := (ord _ _ _ _ hq hit).mp (by omega)
    have diff := range_closed p ord full sound (show i ≤ t-1 by omega) hq hit (by omega) before.le
    obtain rfl : q = a-1 := by omega
    have add := extra early
    subst r
    have align (j : ℕ) (hj : j ≤ 3*1+1) := follow_closed p ord full sound
      (show i ≤ t-1 by omega) hq (show t-1+j ≤ u+1 by omega)
    have cells (j : ℕ) (lj : 0 < j) (hj : j < 3*1+1) :
        atSite (relabel A (solve A n)) (t-1+j) true = atSite C (a-1+j) true := by
      apply p.block_cell pay (align _ hj.le)
      · rw [show t-1+j-1=t-1+(j-1) by omega,show a-1+j-1=a-1+(j-1) by omega]
        exact align _ (by omega)
      · rw [Nat.add_assoc,Nat.add_assoc]
        exact align _ hj
    apply pref.no_repeat_three end' v fixed lo head (solve A n) (show i≤t-1 by omega) hr (by omega)
    intro j lj hj
    have l := cells (j-(t-1)) (by omega) (by omega)
    have z := cells (j+1-(t-1)) (by omega) (by omega)
    rw [Nat.add_sub_of_le lj.le] at l
    rw [Nat.add_sub_of_le (show t-1 ≤ j+1 by omega),
      show a-1+(j+1-(t-1)) = a-1+(j-(t-1))+1 by omega] at z
    rw [z,l]
    rcases (show a ≤ a-1+(j-(t-1)) by omega).eq_or_lt with e|lt
    · rw [←e];exact add
    exact per.cell lt (by omega)
  subst t
  have align (j : ℕ) (hj : j ≤ 3*r) := follow_closed p ord full sound le_rfl hit
    (show i+j ≤ u+1 by omega)
  have cells (j : ℕ) (lj : 0 < j) (hj : j < 3*r) :
      atSite (relabel A (solve A n)) (i+j) true = atSite C (a+j) true := by
    apply p.block_cell pay (align _ hj.le)
    · rw [show i+j-1 = i+(j-1) by omega,show a+j-1 = a+(j-1) by omega]
      exact align _ (by omega)
    · rw [Nat.add_assoc,Nat.add_assoc]
      exact align _ hj
  have same : (entry A (i+r)).p = (entry A i).p := by
    have h1 := p.period _ _ hit
    have h2 := p.period _ _ (align r (by omega))
    rw [(relabel_mirror A (solve A n)).periods] at h1 h2
    exact h2.trans ((per.per a (by omega) (by omega)).trans h1.symm)
  obtain ⟨j,lj,hj,s,test⟩ := pref.first_zero fixed lo (by omega) hr head same
  apply run_final pref end' (solve A n) test (d:=2*r) (by omega) (by omega) hr le_rfl (.inr rfl) _ v
  intro y hy
  have l := cells (j+y-i) (by omega) (by omega)
  have z := cells (j+(y+r)-i) (by omega) (by omega)
  rw [Nat.add_sub_of_le (by omega : i ≤ j+y)] at l
  rw [Nat.add_sub_of_le (show i ≤ j+(y+r) by omega),
    show a+(j+(y+r)-i) = a+(j+y-i)+r by omega] at z
  exact z.trans ((per.cell (by omega) (by omega)).trans l.symm)

end Burnside253.Incoming.PrefixMatch

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
variable {m n k N K u a c r : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p v : ℕ → ℕ} {O Y : Config m} {A C : Chain}
    {g : Cube T (withRoots T) one N p O} {l : Cube T (withRoots T) one K v Y}
    {L U F X : Wd m}

/-- The comparison chart is only required to pass the zero test.
The fit is used on the shared prefix alone. -/
theorem Records.final_unit_chart_tight [Burnside253.Paths.Hub.Stable T] {M : ℕ} {q : ℕ → ℕ} {B : Chain} {O' : Config m}
    {f : Cube T (withRoots T) one M q O'} (h : Records g A)
    (ix : Index (nextRoots T one) N p O) [Forward ix L.length]
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (ct : Contact g l (Incoming.solve A n)) (il : Index (nextRoots T one) K v Y)
    (hl : Records l C) (lb : 191 ≤ n)
    (hf : Records f B) (iy : Index (nextRoots T one) M q O') [Forward iy L.length]
    (tf : ∀ j, live B j → (entry B j).tie = f.priority listCode j)
    (zero : Incoming.ZeroTest B n) (fit : Fits (nextRoots T one).set (n+44) L)
    (left : L <+: O'.w) (pre : L <+: O.w)
    (miss : ¬ ReachesLeft Y.w L F)
    (onA : On K a) (after : F.length + 21*v a ≤ (Y.s a).stop)
    (per : Incoming.Repeated C a (a+3*1) 1)
    (boundary : FinalBoundary T one Y v K C a F.length)
    (last : MatchSites N K (g.v (Incoming.solve A n)) Y u c)
    (equal : p (u-1) = p u) (room : (O.s u).start+32*p u ≤ L.length) : c < a+3*1 := by
  by_contra! high
  have hr := per.pos
  have cu := last.2.1
  have width : Square.Rich (nextRoots T one) (g.v (Incoming.solve A n)).w (p u)
      ((g.v (Incoming.solve A n)).s u) := by
    rw [last.span (g.valid _).toOrdered l.pin_start ct.word,
      last.period (g.valid _).toOrdered l.pin_start ct.word,ct.word]
    exact il.rich45 cu
  have st : F.length ≤ ((g.v (Incoming.solve A n)).s u).start := by
    rw [last.2.2]
    have cross := il.gap31 onA (show On K (a+1) from ⟨by have := onA.1;omega, by have := cu.2;omega⟩) cu (by omega) (by omega)
    omega
  have comparison : ChartOf T O'.w B := .make f iy hf tf
  obtain ⟨i,first,iu,wide,before⟩ := cushed_left_fixed h ix (by omega)
    (comparison.membership.mpr zero) left pre
    (by rw [ct.word];exact miss : ¬ ReachesLeft (g.v (Incoming.solve A n)).w L F)
    last.1 (by omega) width st
  have someHit : ∃ j, MatchSites N K (g.v (Incoming.solve A n)) Y i j := by
    rcases wide with rfl|wide
    · exact ⟨_,last⟩
    exact ct.hit_rich il first.1 wide
  obtain ⟨s,hit⟩ := someHit
  have bar := l.pin_start.bar a onA
  rw [← ct.word] at bar
  have sa := (il.le_start hit.2.1 onA).mpr
    (hit.2.2.symm.le.trans (before bar (by have := il.width_lower onA;omega) after))
  obtain ⟨Z,ex⟩ := pre
  obtain ⟨Q,ey⟩ := left
  have prop (j : ℕ) (lo : i ≤ j) (hi : j < u) :=
    h.viewer32 hf ix iy ex.symm ey.symm tg tf (by omega) zero first last.1 equal room lo hi
  have full (j : ℕ) (lo : i ≤ j) (hi : j ≤ u) :
      ∃ t, MatchSites N K (g.v (Incoming.solve A n)) Y j t := by
    rcases hi.eq_or_lt with eq|lt
    · subst j;exact ⟨_,last⟩
    exact ct.hit_shown il ⟨first.1.1.trans_le lo,lt.le.trans last.1.2⟩ (prop j lo lt).2.2
  have sound := fun j lo hi => (prop j lo hi).2.1
  have pair := ct.paired h hl
  have eq := Incoming.PrefixMatch.range_closed pair ct.order full sound
    le_rfl hit last le_rfl (by omega)
  obtain ⟨z,rfl⟩ := Nat.exists_eq_succ_of_ne_zero last.1.1.ne'
  have nz : 0 < z := by have := first.1.1; omega
  have pref := h.viewer_prefix hf ix iy ex.symm ey.symm tg tf last.1 (by omega) nz (by omega)
  have key : Incoming.PrefixMatch.EndTest A B n z := by
    rcases h.viewer_tables32 hf ix iy ex.symm ey.symm tg tf last.1 nz equal room with good|trim
    · exact good.end_test
    · exact fun _ _ => trim.continues_at
  have align := Incoming.PrefixMatch.follow_closed pair ct.order full sound
    le_rfl hit (show i+(a-s) ≤ z+1 by omega)
  rw [Nat.add_sub_of_le sa] at align
  apply high.not_gt
  apply pref.limit_final key zero (h.head first) first.1.1 pair ct.order full sound
    h.force_valid (ct.paidBlock h hl) (Nat.le_add_right _ _) align last le_rfl per rfl
  intro earlier
  apply boundary s hit.2.1
  · intro d I bar wide room'
    rw [← hit.2.2]
    exact before (by rw [ct.word];exact bar) wide room'
  intro j lo hi
  have m := Incoming.PrefixMatch.follow_closed pair ct.order full sound
    le_rfl hit (show i+(j-s) ≤ z+1 by omega)
  rw [Nat.add_sub_of_le lo] at m
  obtain ⟨b,nxt⟩ := full (i+(j-s)+1) (by omega) (by omega)
  exact (ct.sound h hl m nxt (sound _ (by omega) (by omega))).2

theorem Records.final_unit_tight [Burnside253.Paths.Hub.Stable T] (h : Records g A)
    (ix : Index (nextRoots T one) N p O) [Forward ix L.length]
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (ct : Contact g l (Incoming.solve A n)) (il : Index (nextRoots T one) K v Y)
    (hl : Records l C) (lb : 191 ≤ n)
    (fixed : X ∈ Decided.fixedWords T) (left : L <+: X) (pre : L <+: O.w)
    (miss : ¬ ReachesLeft Y.w L F)
    (onA : On K a) (after : F.length + 21*v a ≤ (Y.s a).stop)
    (per : Incoming.Repeated C a (a+3*1) 1)
    (boundary : FinalBoundary T one Y v K C a F.length)
    (last : MatchSites N K (g.v (Incoming.solve A n)) Y u c)
    (equal : p (u-1) = p u) (room : (O.s u).start+32*p u ≤ L.length) : c < a+3*1 := by
  have fit := (TailChart.fixed_strip (by omega) fixed).2.infix left.isInfix
  rw [← nextRoots_eq T (withRoots T) one rfl] at fit
  obtain ⟨N',q,Q,B,f,iy,word,hf,tf,front,zero⟩ := front_fixed one fixed
  haveI := front L.length
  rw [←word] at left
  exact h.final_unit_chart_tight ix tg ct il hl lb hf iy tf zero fit left pre miss
    onA after per boundary last equal room

open FreeGroup (invRev)

/-- Right-hand version. The reflected output list may be chosen
independently. The hypothesis on its repeated entries is stated in its
own indexing, while the matched site is given in the original list. -/
theorem Records.final_unit_right_tight [Burnside253.Paths.Hub.Stable T] {v' : ℕ → ℕ} {C' : Chain} {Y' : Config m}
    {l' : Cube T (withRoots T) one K v' Y'}
    (h : Records g A) (ix : Index (nextRoots T one) N p O) [back : Backward ix L.length]
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (ct : Contact g l (Incoming.solve A n)) (il : Index (nextRoots T one) K v Y)
    (il' : Index (nextRoots T one) K v' Y') (hl' : Records l' C')
    (final : Reflected K v v' Y Y') (lb : 191 ≤ n)
    (fixed : invRev X ∈ Decided.fixedWords T) (right : L <:+ X) (suf : L <:+ O.w)
    (miss : ¬ ReachesRight Y.w L F)
    (onA : On K a) (after : F.length + 21*v' a ≤ (Y'.s a).stop)
    (per : Incoming.Repeated C' a (a+3*1) 1)
    (boundary : FinalBoundary T one Y' v' K C' a F.length)
    (last : MatchSites N K (g.v (Incoming.solve A n)) Y u c)
    (nxt : On N (u+1)) (equal : p (u+1) = p u)
    (room : O.w.length - (O.s u).stop + 32*p u ≤ L.length) : K+1-c < a+3*1 := by
  have rev := final.word
  obtain ⟨q,Q,B,f,base,iz,hf,tf⟩ := g.reversed_chart ix (by omega)
  have old := base.word
  haveI : Forward iz (invRev L).length := by
    rw [FreeGroup.invRev_length]
    exact back.mirror base iz
  have out := h.reflect_output hf base tg tf
  have contact : Contact f l' (Incoming.solve B n) :=
    ⟨by rw [out.word,ct.word,rev]⟩
  have edge : MatchSites N K (f.v (Incoming.solve B n)) Y' (N+1-u) (K+1-c) := by
    refine ⟨last.1.reverse,last.2.1.reverse,?_⟩
    rw [out.start last.1,final.start last.2.1,last.span (g.valid _).toOrdered l.pin_start ct.word,
      ct.word]
  have absent : ¬ReachesLeft Y'.w (invRev L) (invRev F) := by
    rw [rev]
    rintro ⟨W,h₁,h₂,h₃⟩
    have a₁ := S71d.invRev_suffix_of_prefix h₁
    have a₂ := S71d.invRev_suffix_of_prefix h₂
    rw [FreeGroup.invRev_invRev] at a₁ a₂
    rw [FreeGroup.invRev_length] at h₃
    exact miss ⟨_,a₁,a₂,by rwa [FreeGroup.invRev_length]⟩
  exact hf.final_unit_tight iz tf contact il' hl' lb fixed (prefix_invRev_of_suffix right)
    (by rw [old];exact prefix_invRev_of_suffix suf) absent onA
    (by rwa [FreeGroup.invRev_length]) per (by rwa [FreeGroup.invRev_length]) edge
    (by rw [show N+1-u-1=N+1-(u+1) by omega,base.period _ nxt,base.period _ last.1,equal])
    (by rw [base.start last.1,base.period _ last.1,FreeGroup.invRev_length];exact room)


end Burnside253.Paths.Track
end

-- Burnside253/FinalUnit
section
-- SPDX-License-Identifier: GPL-3.0-only

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k N K t i j u a b c r s : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p v v' : ℕ → ℕ} {O Y Y' : Config m} {A C C' : Chain}
    {g : Cube T (withRoots T) one N p O} {l : Cube T (withRoots T) one K v Y}
    {l' : Cube T (withRoots T) one K v' Y'}
    {L E R U M V F G X Z W P Q : Wd m}

namespace Records
variable (h : Records g A)
    (ix : Index (nextRoots T one) N p O)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (ct : Contact g l (Incoming.solve A n)) (il : Index (nextRoots T one) K v Y)
    (hl : Records l C) (tl : ∀ j, live C j → (entry C j).tie = l.priority listCode j)
    (lb : 191 ≤ n)
    (prep : Prepared T one L E R U M V Y.w) (word : O.w = U++M++V)
    (left : X ∈ Decided.fixedWords T) (right : Z ∈ Decided.fixedWords T)
    (pre : L <+: X) (suf : R <:+ Z)
    (ml : ¬ ReachesLeft Y.w L F) (mr : ¬ ReachesRight Y.w R G)
    (ss : UnitSlice T Y v K F.length G.length C t u)
include h ix tg ct il hl tl lb prep word left right pre suf ml mr ss

set_option maxHeartbeats 1300000 in
theorem no_final_unit [Burnside253.Paths.Hub.Stable T] [Forward ix U.length] [Backward ix V.length]
    (core : ∀ z, t < z → z < u → Essential (nextRoots T one) Y.w (v z) (Y.s z))
    (mix : Mix T ∨ 211 ≤ n)
    (pA : Incoming.Repeated C (t-1) (t+3*1) 1)
    (boundary : ∀ {v' : ℕ → ℕ} {Y' : Config m} {C' : Chain}
        {l' : Cube T (withRoots T) one K v' Y'},
        Reflected K v v' Y Y' → Records l' C' →
        (∀ j, live C' j → (entry C' j).tie = l'.priority listCode j) →
        56*v u < (Y.s u).width → FinalBoundary T one Y' v' K C' (K+1-u) G.length)
    (len : t+7 ≤ u) (structured : SplitCenter (nextRoots T one) M) : False := by
  obtain ⟨v',Y',C',l',base,il',hl',tl'⟩ := l.reversed_chart il (by omega)
  have back := ss.back base hl' tl'
  have low := ss.first.1.1
  have high := ss.last.1.2
  have pB : Incoming.Repeated C' (K+1-u) (K+1-u+3*1) 1 :=
    ⟨by omega,by omega,fun _ l q => back.per _ (by omega) (by omega),
      fun _ l q => back.eq _ (by omega) (by omega)⟩
  have full := h.cush_full ix tg ct il hl tl lb prep word left right pre suf ml mr ss core mix len
  obtain ⟨b,lt,gt,peak,loud⟩ := h.unit_one_peak232 ix tg ct il hl tl (by omega) prep word left right pre suf ml mr ss full len
  have wide : 56*v u < (Y.s u).width := by
    have here := ss.on (u-1) (by omega) (by omega)
    have live := hl.isOn.mpr here
    have estimate := hl.unit_one_mean_estimate tl ss peak lt gt
      (show t < u-1 by omega) (by omega) false false
    have cost : (entry C (u-1)).F false false false = ((Y.s (u-1)).width : ℤ) := by
      have length := hl.length_at live zero
      rw [l.start] at length
      exact length
    rw [cost,hl.period _ live] at estimate
    have h := mul_le_mul_of_nonneg_right (show 112 ≤ (n:ℤ)-77 by omega)
      (Int.natCast_nonneg (v (u-1)))
    obtain ⟨_,width,per⟩ := ss.move (u-1) (by omega) (by omega)
    rw [show u-1+1=u by omega] at width per
    omega
  have bd := boundary base hl' tl' wide
  have ml' : ¬ReachesLeft Y.w U F := by
    rintro ⟨D,d,q,e⟩
    exact ml ⟨D,d,q.trans prep.left,e⟩
  have mr' : ¬ReachesRight Y.w V G := by
    rintro ⟨D,d,q,e⟩
    exact mr ⟨D,d,q.trans prep.right,e⟩
  let j := t+3
  have lj : t+3 ≤ j := by unfold j;omega
  have uj : j+1+3 ≤ u := by unfold j;omega
  obtain ⟨i,first⟩ := full j (by omega) (by omega)
  obtain ⟨i',last⟩ := full (j+1) (by omega) (by omega)
  have data {i a : ℕ} := h.unit_one_strength (i:=i) (j:=a) ct hl tl (by omega) ss full peak lt gt loud
  obtain ⟨w,pl,_⟩ := data first (by omega) (by omega)
  obtain ⟨w',_,pr⟩ := data last (by omega) (by omega)
  have low : U.length < (O.s i).start+32*p i := by
    by_contra! room
    have cut := h.pair_unit_tight ix tg ct il hl lb left (prep.left.trans pre)
      ⟨M++V,by rw [word,List.append_assoc]⟩ ml' ss.first.1 ss.first.2 pA first pl room
    omega
  have high : (O.s i').stop < U.length+M.length+32*p i' := by
    by_contra! room
    have lim := (g.pin_start.bar _ last.1).bound
    rw [word,List.length_append,List.length_append] at lim
    have nxt := (h.unit_one_neighbors232 ct hl tl ss full loud last
      (by omega) (by omega)).2.1
    have cut := h.final_unit_right_tight ix tg ct il il' hl' base lb
      (fixed_rev146 (by omega) right) (prep.right.trans suf) ⟨U++M,word.symm⟩ mr'
      ss.last.1.reverse (ss.before base) pB bd last nxt pr (by rw [word,List.length_append,List.length_append];omega)
    omega
  have per : p i' = p i := by
    rw [first.period (g.valid _).toOrdered l.pin_start ct.word,
      last.period (g.valid _).toOrdered l.pin_start ct.word,
      (ss.move j (by omega) (by omega)).2.2]
  have bar := g.pin_start.bar _ first.1
  have bar' := g.pin_start.bar _ last.1
  rw [word] at bar bar'
  rw [per] at bar' high w'
  obtain ⟨f₁,f₂⟩ := ix.strict first.1 last.1 ((ct.order _ _ _ _ first last).mpr (by omega))
  exact structured.not_pair32 bar bar' f₁ f₂ (by have := w.1;omega) (by have := w'.1;omega) low high
#print axioms no_final_unit

end Records
end Burnside253.Paths.Track
end

-- Burnside253/FinalReject
section
-- SPDX-License-Identifier: GPL-3.0-only

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k N K t i j u a b c r s : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p v v' : ℕ → ℕ} {O Y Y' : Config m} {A C C' : Chain}
    {g : Cube T (withRoots T) one N p O} {l : Cube T (withRoots T) one K v Y}
    {l' : Cube T (withRoots T) one K v' Y'}
    {L E R U M V F G X Z W P Q : Wd m}
open Square (Bar Span Rich)
variable {B D : Wd m} {I J : Span} {q : ℕ}

theorem final_slice
    (il : Index (nextRoots T one) K v Y)
    (ss : StrictShift Y v K B.length W.length t u 1)
    (short : (Y.s t).width < W.length+v t)
    (dist : F.length=B.length+W.length)
    (room : F.length+9*W.length+G.length ≤ Y.w.length) :
    ∃ b, t ≤ b ∧ b+7 ≤ u ∧ F.length+21*v b ≤ (Y.s b).stop ∧
      (Y.s (b+7)).start+21*v (b+7)+G.length ≤ Y.w.length ∧
      (b+7=u → (Y.s u).stop < B.length+9*W.length+21*v u) := by
  have lo := ss.first.2.1
  have hi := ss.lo
  have wide := il.width_lower ss.first.1
  have h := ss.room
  by_cases top : F.length+21*v t ≤ (Y.s t).stop
  · have last := (ss.advance le_rfl (by omega) 7 (by unfold Span.stop;omega)).1
    have endp := ss.advance_cushion le_rfl 7 last
    have same := ss.per_advance le_rfl 7 last
    simp only [Nat.mul_one] at endp same
    refine ⟨t,by omega,by omega,top,by omega,?_⟩
    intro e
    have size := (ss.advance le_rfl (by omega) 7 (by unfold Span.stop;omega)).2
    rw [show t+7*1=u by omega] at size
    rw [e] at same endp
    unfold Span.stop at size ⊢
    omega
  obtain ⟨l,k⟩ := ss.advance le_rfl (by omega) 8 (by unfold Span.stop at top ⊢;omega)
  have endp := ss.advance_cushion le_rfl 8 l
  have same := ss.per_advance le_rfl 8 l
  obtain ⟨start,width,per⟩ := ss.move t le_rfl ss.room
  rw [show t+8*1=t+1+7 by omega] at endp same k
  refine ⟨t+1,by omega,by omega,by unfold Span.stop;omega,by unfold Span.stop at top;omega,?_⟩
  intro e
  rw [e] at same k
  omega

set_option maxHeartbeats 1600000 in
theorem Prepared.reject_final [Burnside253.Paths.Hub.Stable T] (mix : Mix T)
    (prep : Prepared T one L E R U M V D)
    (lb : 191 ≤ n) (left : X ∈ Decided.fixedWords T) (right : Z ∈ Decided.fixedWords T)
    (pre : L <+: X) (suf : R <:+ Z)
    (ml : ¬ ReachesLeft D L F) (mr : ¬ ReachesRight D R G)
    (structured : SplitCenter (nextRoots T one) M)
    (ha : NewFree T W)
    (word : D=P++(List.replicate 119 W).flatten++Q)
    (late : F.length=P.length+110*W.length)
    (room : F.length+9*W.length+G.length ≤ D.length)
    (eq : D=B++ten W++Q)
    (dist : B.length=P.length+109*W.length)
    (rich45 : Rich (nextRoots T one) D q I)
    (best : HeavyFinal T one D P.length W.length q)
    (small : I.width < W.length+q)
    (first : I.start≤F.length) (last : F.length<I.start+W.length) : False := by
  have fl := (show Computed T D D from prep.fixed).input (by omega)
  obtain ⟨K,v,Y,C,l,il,ey,hl,tl,atlas⟩ := Orbit.chart (by omega) fl ha eq
  rw [←ey] at prep ml mr eq room rich45 best word
  have wide := rich45.width
  have power : F.length=B.length+W.length := by omega
  have it : Orbit.inner B.length W.length I := by unfold Orbit.inner Span.stop;omega
  have phase := Orbit.top rich45 it (fun d J rj jt => best _ _ rj (by have := jt.1;omega)
    (by have := jt.2;omega))
  obtain ⟨i,site,si,vi⟩ := atlas.find rich45 it phase
  obtain ⟨t,u,r,ss,all,core⟩ := atlas.ends_exact ⟨i,site⟩
  have unit := Prepared.unit_block (.inl mix) prep lb left right pre suf ml mr
    power (by omega) eq ha il hl tl ss core
  subst r
  obtain ⟨lo,hi⟩ := (all i).mp site
  have head : t=i := by
    by_contra ne
    have next := (ss.range (t+1) ⟨by omega,ss.room⟩).1
    have e := (il.le_start next site.1).mp (by omega)
    have st := (ss.move _ le_rfl ss.room).1
    have early := ss.first.2.1
    rw [si] at e
    omega
  subst i
  rw [←vi] at best small
  rw [←si] at small
  obtain ⟨b,lo,hi,front,rear,clip⟩ := final_slice il ss small power room
  have band := CushBand.cut (F:=F) (G:=G) (t:=b) (u:=b+7) ss hl tl eq
    lo (by omega) hi front rear
  have slice : UnitSlice T Y v K F.length G.length C b (b+7) := by
    refine ⟨band,fun j hj => ⟨band.on j hj.1 hj.2,trivial⟩,?_⟩
    intro j lj hj
    exact ⟨trivial,(ss.move j (by omega) (by omega)).2⟩
  have pad := hl.final_left_block tl il word best atlas all ss dist small
  have pA : Incoming.Repeated C (b-1) (b+3*1) 1 :=
    ⟨by have := pad.start;omega,by omega,
      fun _ l h => pad.per _ (by omega) (by omega),
      fun _ l h => pad.eq _ (by omega) (by omega)⟩
  obtain ⟨N,p,O,A,g,ix,e,h,tg,fw,bw,out⟩ := flex_ends one prep.output
    (show U.length+V.length ≤ (U++M++V).length by simp only [List.length_append];omega)
  have ct : Contact g l (Incoming.solve A n) := ⟨out⟩
  apply h.no_final_unit ix tg ct il hl tl lb prep e left right pre suf ml mr slice
    (fun z l h => core z (by omega) (by omega)) (.inl mix) pA _ (by omega) structured
  intro v' Y' C' l' base hl' tl' width
  rcases hi.eq_or_lt with atEnd|inside
  · have last := clip atEnd
    rw [atEnd] at width ⊢
    have per := ss.per_advance le_rfl (u-t) (by omega)
    rw [show t+(u-t)*1=u by omega] at per
    exact hl.final_boundary hl' tl base il word eq (by rw [per];exact best)
      atlas all ss dist (by omega) (by omega) last width
  intro s on before loud
  have back := ss.mirror_block eq base hl' tl'
  have early := ss.first.1.1
  have limit := ss.last.1.2
  exact back.cell (by omega) (by omega)

end Burnside253.Paths.Track
end

-- Burnside253/CapFinal
section
-- SPDX-License-Identifier: GPL-3.0-only

namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {L P Q Z R X D E a U V M G F : Wd m}

theorem no_rich_final [Stable T] (mix : Mix T)
    (prep : Prepared T hn L E R U M V D)
    (lb : 191 ≤ n) (left : X ∈ Decided.fixedWords T) (right : Z ∈ Decided.fixedWords T)
    (pre : L <+: X) (suf : R <:+ Z)
    (ml : ¬ ReachesLeft D L F) (mr : ¬ ReachesRight D R G)
    (structured : SplitCenter (nextRoots T hn) M)
    (ha : NewFree T a)
    (word : D=P++(List.replicate 119 a).flatten++Q)
    (late : F.length=P.length+110*a.length)
    (room : F.length+9*a.length+G.length ≤ D.length) :
    ¬∃ q I, Square.Rich (nextRoots T hn) D q I ∧ P.length < I.start ∧ I.stop < P.length+119*a.length := by
  rintro ⟨q,I,ri,l,h⟩
  obtain ⟨r,K,rk,lo,hi,top⟩ := heavy_final ri l h
  have short := final_short ha word rk lo hi
  obtain ⟨J,rj,small,_,under,above⟩ := align_final (F:=F) word (by omega) (by omega) rk short lo hi
  let B := P++(List.replicate 109 a).flatten
  have dist : B.length=P.length+109*a.length := by
    rw [show B=P++(List.replicate 109 a).flatten by rfl,List.length_append,length_flatten_replicate]
  have eq : D=B++ten a++Q := by
    rw [word,show 119=109+10 by decide,flatten_replicate_add,← List.append_assoc]
    rfl
  exact Prepared.reject_final mix prep lb left right pre suf ml mr structured ha word late room
    eq dist rj top small under above

#print axioms no_rich_final
end Burnside253.Paths.WindowTurn
end
