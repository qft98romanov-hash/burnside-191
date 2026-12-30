module
public import CyclicBase
public import Stage07

@[expose] public section

-- Burnside253/CornerLoss
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! A contact measured before a turn pays for the loss of a neighbour.
This estimate applies even when that neighbour has fewer than 32 periods. -/
namespace Burnside253.Geometry
variable {α : Type} {S : Family α} {w v : List α} {x y z : Line α}
    {s e a b l c d : ℕ}

theorem LeftChange.precise_cut (h : LeftChange S w v y z a b l c d)
    (g : Run w x s e) (hx : S.current x)
    (room : s+20*x.p+(e-a) ≤ e) :
    s+10*x.p < min e l ∧ e < min e l + 10*x.p + (e-a) := by
  have pos := x.pos
  have cut := h.oldCut
  by_cases early : e < l
  · omega
  have side := h.oldSide.bound hx
    (g.restrict (a:=max s l) (b:=min e a) (by omega) (by omega) (by omega))
    (by omega) (by omega)
  omega

theorem LeftChange.precise_carry (h : LeftChange S w v y z a b l c d)
    (g : Run w x s e) (hx : S.current x)
    (room : s+20*x.p+(e-a) ≤ e) :
    ∃ f, Run v x s f ∧ s+10*x.p < f ∧ e < f+10*x.p+(e-a) ∧
      f < e+21*x.p ∧ f < d ∧ min e l ≤ f := by
  obtain ⟨part,loss⟩ := h.precise_cut g hx room
  have pos := x.pos
  have cut := h.newCut
  have bound := h.newRead.bound
  have ord := h.newRead.order
  by_cases early : e < l
  · exact ⟨e,g.copy h.same early (by omega),by omega,by omega,by omega,by omega,by omega⟩
  have keep := (g.restrict (a:=s) (b:=l) le_rfl (by omega)
    (by omega)).copy h.same le_rfl (by omega)
  have left : ∀ i, i+1 = s → v[i]? ≠ some (x.letter i) := by
    intro i hi
    rw [← h.same i (by omega)]
    exact g.left i hi
  obtain ⟨f,hf,run⟩ := extend_right keep left
  obtain ⟨stop,gain⟩ := h.new_cost run hx (by omega) hf
  exact ⟨f,run,by omega,by omega,by omega,stop,by omega⟩

theorem LeftChange.precise_shield {u : Line α} {i j : ℕ}
    (h : LeftChange S w v y z a b l c d)
    (g : Run w x s e) (hx : S.current x)
    (room : s+21*x.p+(e-a) ≤ e)
    (f : Run w u i j) (hu : S.current u)
    (hi : i < s) (hj : j < e) : j < l ∧ Run v u i j := by
  have := h.newCut
  have := h.newRead.bound
  have := h.newRead.order
  have := x.pos
  have := h.oldCut
  by_cases hle : e < l
  · exact ⟨by omega, f.copy h.same (by omega) (by omega)⟩
  have := h.oldSide.bound hx
    (g.restrict (a:=max s l) (b:=min e a) (by omega) (by omega) (by omega))
    (by omega) (by omega)
  have := (f.ordered_overlap g hu hx hi hj).2.1
  exact ⟨by omega, f.copy h.same (by omega) (by omega)⟩
end Burnside253.Geometry

namespace Burnside253.Paths.Square
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
variable {m n k p q : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n} {A B : Wd m} {I I' J J' : Span}

theorem Side.loss_left (ed : Side T D q A B J J') (sel : D.Rel = Selection.nextRel T k)
    (old : Bar (nextRoots T hn) A p I) (now : Bar (nextRoots T hn) B p I')
    (same : I.start = I'.start) (room : 20*p + I.contact J ≤ I.width) :
    I.width < I'.width + 10*p + I.contact J := by
  obtain ⟨L,U,R,a,S,X,G,Y,ready,corr,_,rfl,rfl,st,_,_,_⟩ := ed
  obtain ⟨y,z,l,c,d,_,change,_⟩ := ready.left_change sel corr
  obtain ⟨_,x,cx,rfl,read⟩ := old
  unfold Span.contact at room ⊢
  rw [st] at room ⊢
  obtain ⟨f,run,start,loss,_,_⟩ := change.precise_carry read cx (by unfold Span.stop at *;omega)
  obtain ⟨wide,z,_,pz,rz⟩ := now
  have eq := eq_of_one (run.common rz.toReads (l:=I.start) (r:=I.start+x.p)
    le_rfl same.ge (by omega) (by unfold Span.stop;omega)) pz.symm (by omega)
  subst z
  have := x.pos
  have stop := (run.coincide rz (by omega) (by unfold Span.stop;omega)).2
  unfold Span.stop at stop loss ⊢
  omega

theorem Span.reflect_contact {w : ℕ} (fi : I.stop ≤ w) (fj : J.stop ≤ w) :
    (J.reflect w).contact (I.reflect w) = I.contact J := by
  rw [Span.contact,Span.end_refl fj]
  simp only [Span.reflect,Span.contact,Span.stop] at *
  omega

theorem Side.loss_right (ed : Side T D q A B J J') (sel : D.Rel = Selection.nextRel T k)
    (old : Bar (nextRoots T hn) A p I) (now : Bar (nextRoots T hn) B p I')
    (same : A.length-I.stop = B.length-I'.stop)
    (room : 20*p + J.contact I ≤ I.width) :
    I.width < I'.width + 10*p + J.contact I := by
  have eq := Span.reflect_contact (ed.bars sel hn).1.bound old.bound
  have e := (ed.mirror sel).loss_left sel (old.mirror sel) (now.mirror sel) same
    (by rw [eq];exact room)
  rw [eq] at e
  exact e

end Burnside253.Paths.Square
end

-- Burnside253/CornerMixed
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! The mixed case: a right intersection before a turn and a left
intersection after it. Reflect the output and align the two central
streams using the residual of the complement. -/
namespace Burnside253.Geometry
open BurnsideOdd
variable {α : Type} {x x' y z : Line α} {S : Family α} {s t u v l r : ℕ}

/-- Moving both origins preserves a phase agreement established on
one period. -/
theorem Line.phase (eq : x.p = x'.p)
    (h : ∀ i, i < x.p → x.letter (l+i) = x'.letter (r+i)) :
    ∀ i, x.letter (l+i) = x'.letter (r+i) := by
  intro i
  have e := Nat.mod_add_div' i x.p
  conv => lhs; rw [← e,← Nat.add_assoc,periodic_add_mul x.periodic]
  conv => rhs; rw [← e,← Nat.add_assoc,eq,periodic_add_mul x'.periodic,← eq]
  exact h _ (Nat.mod_lt i x.pos)

/-- Compare the two intersections in the orientation of the old
central stream. The old right boundary is moved forward by 42 periods.
The meeting and length inequalities need no rounding. -/
theorem two_rights (hx : S.current x) (hx' : S.current x')
    (hy : S.current y) (hz : S.current z)
    (xy : x ≠ y) (xz : x' ≠ z) (h : Match x y s u) (g : Match x' z t v)
    (eq : x.p = x'.p) (align : ∀ i, x.letter (l+i) = x'.letter (r+i))
    (rt : r ≤ t) (meet : s+52*x.p+r ≤ l+t+v) :
    s+u+r+31*x.p < l+t := by
  by_contra! bad
  obtain ⟨u₁,u₂,_⟩ := overlap hx hy xy h
  obtain ⟨v₁,v₂,_⟩ := overlap hx' hz xz g
  have ly : y.p < 10*x.p := by
    by_contra! le
    exact S.exclude hx hy le s s (fun i hi => h _ (by omega) (by omega))
  have lz : z.p < 10*x.p := by
    by_contra! le
    exact S.exclude hx' hz (by omega) t t (fun i hi => g _ (by omega) (by omega))
  let d := 10*x.p-y.p
  let e := 10*x.p-z.p
  have hd : y.p+d = 10*x.p := Nat.add_sub_of_le ly.le
  have he : z.p+e = 10*x.p := Nat.add_sub_of_le lz.le
  have first := h.short_shift 42 hd
  have next := g.short_shift 0 (show z.p+e = 10*x'.p by omega)
  rw [zero_mul,Nat.add_zero] at next
  have second : ∀ i, l+(t-r)+z.p ≤ i → i < l+(t-r)+v →
      x.letter (i+e) = x.letter i := by
    intro i lo hi
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show l ≤ i by omega)
    rw [Nat.add_assoc,align,align,← Nat.add_assoc]
    exact next _ (by omega) (by omega)
  have := x.two_shifts (by omega : 0 < d) (by omega : 0 < e) first second
    (by omega) (by omega) (by omega)
  omega

end Burnside253.Geometry

namespace Burnside253.Paths.Square
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open FreeGroup (invRev)
variable {m n k p q r : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n} {A B L U R a S : Wd m} {I I' J J' K : Span}
    {x x' : Line (Fin m × Bool)}

private theorem old_stream (h : Ready T D L U R a S)
    (read : Run (L++U++R) x L.length (L.length+U.length)) (px : x.p = a.length) :
    ∀ i, some (x.letter (L.length+i)) = pw a i := by
  have eq : x.p = (lineOf a h.root.prim 0).p := px
  have start := h.large
  have pre : U <+: (List.replicate n a).flatten := ⟨S,h.eq⟩
  have ph := Line.phase (l:=L.length) (r:=0) eq (by
    intro i hi
    apply Option.some.inj
    rw [← read.at_pos _ (by omega) (by omega),at_middle _ _ _ (by omega),
      lineOf_pw,Nat.zero_add,Nat.zero_add]
    rw [List.getElem?_eq_getElem (show i < U.length by omega)]
    exact (pw_eq_of_prefix pre (by omega)).symm)
  intro i
  rw [ph,lineOf_pw,Nat.zero_add,Nat.zero_add]

/-- Compare A with the reflected output. Here l and r are the origins
of the same surviving subword of the original power in the two phased
streams. -/
theorem Side.corner_phase (ed : Side T D p A B I I')
    (sel : D.Rel = Selection.nextRel T k)
    (rx : Run A x I.start I.stop)
    (rx' : Run (invRev B) x' (I'.reflect B.length).start (I'.reflect B.length).stop)
    (px : x.p = p) (px' : x'.p = p) :
    ∃ l r, l ≤ I.stop+10*p ∧ (I'.reflect B.length).start ≤ r ∧ r+11*p ≤ (I'.reflect B.length).stop ∧
      I.start+n*p+r ≤ l+(I'.reflect B.length).stop+10*p ∧
      ∀ i, x.letter (l+i) = x'.letter (r+i) := by
  obtain ⟨L,U,R,a,S,X,G,Y,t,g,rfl,rfl,rfl,st,st',wd,wd'⟩ := ed
  obtain ⟨hm,L',d₁,d₂,d₃,V,e₁,e₂,e₃,R',P,Q,cut,hp,hq,rfl⟩ := g
  obtain ⟨bd,be,_,_,long,_⟩ := t.margins sel cut hp hq hm
  have old : Run (L++U++R) x L.length (L.length+U.length) := by
    rw [Span.stop,st,wd] at rx
    exact rx
  have text : U++invRev e₁++invRev V++invRev d₂ = (List.replicate n a).flatten := by
    rw [← t.eq,← (show invRev (invRev S) = S from FreeGroup.invRev_invRev),cut.hv]
    simp only [FreeGroup.invRev_append,List.append_assoc]
  have newText : invRev (X++(P++V++Q)++Y) =
      (invRev Y++invRev Q)++invRev V++(invRev P++invRev X) := by
    simp only [FreeGroup.invRev_append,List.append_assoc]
  have size := congrArg List.length text
  simp only [List.length_append,FreeGroup.invRev_length,length_flatten_replicate] at size
  let l := L.length+(U++invRev e₁).length
  let r := (invRev Y++invRev Q).length
  have ll : l = L.length+(U.length+e₁.length) := by
    simp only [l,List.length_append,FreeGroup.invRev_length]
  have rr : r = Y.length+Q.length := by
    simp only [r,List.length_append,FreeGroup.invRev_length]
  let J := I'.reflect (X++(P++V++Q)++Y).length
  have a₀ : J.start = Y.length := by
    simp only [J,Span.reflect,Span.stop,st',wd',List.length_append];omega
  have b₀ : J.stop = Y.length+P.length+V.length+Q.length := by
    rw [Span.stop,a₀]
    simp only [J,Span.width_reflect,wd',List.length_append];omega
  change Run _ _ J.start J.stop at rx'
  change ∃ l r, l ≤ I.stop+10*a.length ∧ J.start ≤ r ∧ r+11*a.length ≤ J.stop ∧
    I.start+n*a.length+r ≤ l+J.stop+10*a.length ∧ _
  rw [Span.stop,st,wd]
  refine ⟨l,r,by omega,by omega,by omega,by omega,Line.phase (px.trans px'.symm) ?_⟩
  intro i hi
  have iv : i < (invRev V).length := by rw [FreeGroup.invRev_length];omega
  apply Option.some.inj
  rw [← rx'.at_pos (r+i) (by omega) (by omega),newText,at_middle _ _ _ iv]
  change some (x.letter (L.length+(U++invRev e₁).length+i)) = _
  rw [Nat.add_assoc,old_stream t old px]
  have pre : (U++invRev e₁)++invRev V <+: (List.replicate n a).flatten := ⟨_,text⟩
  have len : (U++invRev e₁).length+i < (U++invRev e₁++invRev V).length := by
    simp only [List.length_append];omega
  rw [pw_eq_of_prefix pre len,← List.getElem?_eq_getElem len,
    List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]

/-- The right neighbour has already turned, the left one has not.
The old allowance from the right yields the new reserve for the left. -/
theorem Side.mixed_right (ed : Side T D p A B I I') (sel : D.Rel = Selection.nextRel T k)
    (right : Bar (nextRoots T hn) A q J) (left : Bar (nextRoots T hn) B r K)
    (ord : I.start < J.start) (ord' : K.start < I'.start)
    (upper : I.width + 62*p ≤ n*p + I.contact J) :
    21*p + K.contact I' < I'.width := by
  by_contra! bad
  obtain ⟨old,now⟩ := ed.bars sel hn
  have pos := old.pos
  have total := (ed.cost sel).1
  have u := (old.contact right ord).1
  have v := (left.contact now ord').2
  have lt' : (I'.reflect B.length).start < (K.reflect B.length).start := by
    have := left.order now ord'
    have := now.bound
    simp only [Span.reflect];omega
  have left' := left.mirror sel
  have new' := now.mirror sel
  have eq := Span.reflect_contact left.bound now.bound
  have wold := old.order right ord
  have wnew := new'.order left' lt'
  let M := I'.reflect B.length
  let H := K.reflect B.length
  change M.contact H = K.contact I' at eq
  have ww : M.width = I'.width := rfl
  have ol : J.start ≤ I.stop := by unfold Span.contact at *;omega
  have or' : H.start ≤ M.stop := by unfold Span.contact at *;omega
  obtain ⟨_,x,cx,px,rx⟩ := old
  obtain ⟨_,x',cx',px',rx'⟩ := new'
  obtain ⟨_,y,cy,py,ry⟩ := right
  obtain ⟨_,z,cz,pz,rz⟩ := left'
  have h : Match x y J.start (I.contact J) :=
    rx.common ry.toReads ord.le le_rfl le_rfl wold.le
  have g : Match x' z H.start (M.contact H) :=
    rx'.common rz.toReads lt'.le le_rfl le_rfl wnew.le
  obtain ⟨l,b,early,base,late,span,align⟩ := ed.corner_phase sel rx rx' px px'
  change M.start ≤ b at base
  change b+11*p ≤ M.stop at late
  change I.start+n*p+b ≤ l+M.stop+10*p at span
  have oldEnd : J.start + I.contact J = I.stop := Nat.add_sub_of_le ol
  have newEnd : H.start + M.contact H = M.stop := Nat.add_sub_of_le or'
  have oldLen : I.stop = I.start+I.width := rfl
  have newLen : M.stop = M.start+I'.width := rfl
  have meet : J.start+52*x.p+b ≤ l+H.start+M.contact H := by omega
  have z := two_rights cx cx' cy cz (rx.distinct ry ord wold ol)
    (rx'.distinct rz lt' wnew or') h g (px.trans px'.symm) align (by omega) meet
  omega

theorem Side.mixed_left (ed : Side T D p A B I I') (sel : D.Rel = Selection.nextRel T k)
    (left : Bar (nextRoots T hn) A q J) (right : Bar (nextRoots T hn) B r K)
    (ord : J.start < I.start) (ord' : I'.start < K.start)
    (upper : I.width + 62*p ≤ n*p + J.contact I) :
    21*p + I'.contact K < I'.width := by
  obtain ⟨old,now⟩ := ed.bars sel hn
  have lt : (I.reflect A.length).start < (J.reflect A.length).start := by
    have := left.order old ord
    have := old.bound
    simp only [Span.reflect];omega
  have gt : (K.reflect B.length).start < (I'.reflect B.length).start := by
    have := now.order right ord'
    have := right.bound
    simp only [Span.reflect];omega
  have h := (ed.mirror sel).mixed_right sel (left.mirror sel) (right.mirror sel) lt gt
    (by rw [Span.reflect_contact left.bound old.bound];exact upper)
  rw [Span.reflect_contact now.bound right.bound] at h
  exact h

end Burnside253.Paths.Square
end

-- Burnside253/LyndonCarry
section
-- SPDX-License-Identifier: GPL-3.0-only




/-! Measure a run by the number of periods between two clean cuts.
Changing the neighbour leaves all but the last twenty periods. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k p q d j : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n} {F : Roots (Fin m × Bool)}
    {A B : Wd m} {I J K : Span}

namespace Marked

theorem reflect_lt {X : Wd m} {a b : ℕ} (h : Bar F X a I) (g : Bar F X b J) :
    (J.reflect X.length).start < (I.reflect X.length).start ↔ I.start < J.start := by
  have bound := g.bound
  simp only [Span.reflect]
  constructor
  · intro lt
    rcases lt_trichotomy I.start J.start with e|e|e
    · exact e
    · have := (h.inject g e).1
      subst I;omega
    · have := g.order h e
      omega
  · intro lt
    have := h.order g lt
    omega


theorem reroot {G : Roots (Fin m × Bool)} (h : Marked F A p I j)
    (now : Bar G A p I) : Marked G A p I j := by
  obtain ⟨x,_,rfl,rx,a,lo,hi,clean⟩ := h
  obtain ⟨wide,y,cy,py,ry⟩ := now
  have eq := eq_of_one (rx.common ry.toReads (l:=I.start) (r:=I.start+x.p)
    le_rfl le_rfl (by unfold Span.stop;omega) (by unfold Span.stop;omega)) py.symm (by omega)
  subst y
  exact ⟨x,cy,py,ry,a,lo,hi,clean⟩

theorem width (h : Marked F A p I j) : j*p ≤ I.width := by
  obtain ⟨_,_,_,_,a,l,u,_⟩ := h
  unfold Span.stop at u
  omega

theorem weaken (h : Marked F A p I (j+d)) : Marked F A p I j := by
  obtain ⟨x,c,e,r,a,l,u,t⟩ := h
  rw [Nat.add_mul] at u
  exact ⟨x,c,e,r,a,l,by omega,t⟩

theorem of_long (bar : Bar F A p I) (long : (j+1)*p ≤ I.width) :
    Marked F A p I j := by
  obtain ⟨_,x,cx,rfl,r⟩ := bar
  obtain ⟨a,lo,hi,clean⟩ := x.exists_clean_at I.start
  rw [Nat.succ_mul] at long
  exact ⟨x,cx,rfl,r,a,lo,by unfold Span.stop;omega,clean⟩

theorem mirror (h : Marked F A p I j) (big : 2 ≤ j)
    (rev : Bar F (invRev A) p (I.reflect A.length)) :
    Marked F (invRev A) p (I.reflect A.length) j := by
  obtain ⟨x,cx,rfl,rx,a,lo,hi,clean⟩ := h
  obtain ⟨_,y,cy,py,ry⟩ := rev
  have fit := rx.bound
  have size := Nat.mul_le_mul_right x.p big
  let c := a+x.p
  let r := A.length-c
  have cc : x.clean c := (x.clean_add _).mpr clean
  have clean' : y.clean r := by
    intro d hd lt sq
    have equal (i : ℕ) (l : r-x.p ≤ i) (u : i < r+x.p) :
        some (y.letter i) = (A[A.length-1-i]?).map (fun g => (g.1,!g.2)) := by
      rw [←ry.at_pos i (by unfold r c at *;simp only [Span.reflect];omega)
        (by rw [Span.end_refl fit];unfold r c at *;omega)]
      unfold FreeGroup.invRev
      rw [List.getElem?_reverse (by rw [List.length_map];unfold r c at *;omega),
        List.length_map,List.getElem?_map]
    apply cc d hd (by omega)
    intro i il
    have sp := sq (d-1-i) (by omega)
    have le : d ≤ r := by unfold r c;omega
    rw [show r+y.p+(d-1-i)-d = r-1-i+y.p by omega, y.periodic] at sp
    have cmp := congrArg some sp
    rw [equal (r-1-i) (by omega) (by omega),equal (r+(d-1-i)) (by omega) (by omega),
      show A.length-1-(r-1-i) = c+i by unfold r c;omega,
      show A.length-1-(r+(d-1-i)) = c+i-d by unfold r c;omega,
      rx.at_pos _ (by unfold c;omega) (by unfold c;omega),
      rx.at_pos _ (by unfold c;omega) (by unfold c;omega)] at cmp
    rw [show c+x.p+i-d = c+i-d+x.p by unfold c;omega, x.periodic]
    simp at cmp
    exact Prod.ext cmp.1.symm cmp.2.symm
  let b := A.length-(a+j*x.p)
  refine ⟨y,cy,py,ry,b,?_,?_,?_⟩
  · simp only [Span.reflect,b];omega
  · rw [Span.end_refl fit];unfold b;omega
  · have eq : r = b+(j-1)*y.p := by
      rw [py, Nat.sub_mul,one_mul]
      unfold r c b
      omega
    rw [eq] at clean'
    exact (y.clean_mul _ _).mp clean'

theorem unmirror (bar : Bar F A p I) (big : 2 ≤ j)
    (h : Marked F (invRev A) p (I.reflect A.length) j) : Marked F A p I j := by
  have target : Bar F (invRev (invRev A)) p ((I.reflect A.length).reflect (invRev A).length) := by
    rw [FreeGroup.invRev_invRev,FreeGroup.invRev_length,Span.refl_twice bar.bound];exact bar
  have back := h.mirror big target
  rwa [FreeGroup.invRev_invRev,FreeGroup.invRev_length,Span.refl_twice bar.bound] at back

theorem copy_front (h : Marked F A p I j) (now : Bar F B p K) (same : I.start = K.start)
    (full : SamePrefix A B (I.start+p)) (size : p ≤ I.width)
    (len : I.width ≤ K.width) : Marked F B p K j := by
  obtain ⟨x,cx,rfl,rx,a,lo,hi,clean⟩ := h
  obtain ⟨_,y,cy,py,ry⟩ := now
  have eq : x = y := by
    apply eq_of_one (s:=I.start) (n:=x.p) _ py.symm le_rfl
    intro i l u
    apply Option.some.inj
    rw [←rx.at_pos _ l (by unfold Span.stop;omega),full i u,
      ry.at_pos _ (by omega) (by unfold Span.stop;omega)]
  subst y
  unfold Span.stop at hi
  exact ⟨x,cy,py,ry,a,by omega,by unfold Span.stop;omega,clean⟩

theorem pay16 (h : Marked F A p I (j+16)) (now : Bar F B p K) (same : I.start = K.start)
    (full : SamePrefix A B (I.start+p)) (size : p ≤ I.width)
    (len : I.width ≤ K.width+16*p) : Marked F B p K j := by
  obtain ⟨x,cx,rfl,rx,a,lo,hi,clean⟩ := h
  obtain ⟨_,y,cy,py,ry⟩ := now
  have eq : x = y := by
    apply eq_of_one (s:=I.start) (n:=x.p) _ py.symm le_rfl
    intro i l u
    apply Option.some.inj
    rw [←rx.at_pos _ l (by unfold Span.stop;omega),full i u,
      ry.at_pos _ (by omega) (by unfold Span.stop;omega)]
  subst y
  rw [Nat.add_mul] at hi
  unfold Span.stop at hi
  exact ⟨x,cy,py,ry,a,by omega,by unfold Span.stop;omega,clean⟩

theorem pay_front (h : Marked F A p I (j+20)) (now : Bar F B p K)
    (right : Bar F A q J) (lt : I.start < J.start)
    (same : I.start = K.start) (full : SamePrefix A B (I.start+p))
    (loss : I.width ≤ K.width+10*p+I.contact J) : Marked F B p K j := by
  have early := (show Bar F A p I by
    obtain ⟨x,c,e,r,rest⟩ := h
    have := Marked.width (show Marked F A p I (j+20) from ⟨x,c,e,r,rest⟩)
    rw [Nat.add_mul] at this
    exact Bar.of_long (by omega) c e r).order right lt
  obtain ⟨x,cx,rfl,rx,a,lo,hi,clean⟩ := h
  obtain ⟨_,y,cy,py,ry⟩ := now
  obtain ⟨_,z,cz,_,rz⟩ := right
  have ck := (x.clean_mul _ (j+20)).mpr clean
  have upper : a+(j+20)*x.p < J.start+10*x.p := by
    by_cases inter : J.start ≤ I.stop
    · have mt : Match x z J.start (I.contact J) :=
        rx.common rz.toReads lt.le le_rfl le_rfl early.le
      exact mt.clean_right cx cz (rx.distinct rz lt early inter)
        (by rw [Span.contact, Nat.add_sub_of_le inter];exact hi) ck
    · have := x.pos;omega
  rw [Nat.add_mul] at hi upper
  have endpos : a+j*x.p ≤ K.stop := by
    unfold Span.contact at loss
    unfold Span.stop at loss hi ⊢
    omega
  have eq : x = y := by
    apply eq_of_one (s:=I.start) (n:=x.p) _ py.symm le_rfl
    intro i l u
    apply Option.some.inj
    rw [←rx.at_pos _ l (by omega),full i u,
      ry.at_pos _ (by omega) (by unfold Span.stop;omega)]
  subst y
  exact ⟨x,cy,py,ry,a,by omega,endpos,clean⟩


theorem take_prefix (h : A.take (I.start+10*p) = B.take (K.start+10*p))
    (same : I.start = K.start) : SamePrefix A B (I.start+p) := by
  intro i lt
  have eq := congrArg (fun W : Wd m => W[i]?) h
  rw [List.getElem?_take_of_lt (by omega),List.getElem?_take_of_lt (by omega)] at eq
  exact eq

theorem slide_front {I' J' : Span} (ed : Square.Side T D q A B J J') (sel : D.Rel = Selection.nextRel T k)
    (before : Bar (nextRoots T hn) A p I) (after : Bar (nextRoots T hn) B p I')
    (lt : I.start < J.start) (lt' : I'.start < J'.start) (keep : Front p d A B I I')
    (big : 45 ≤ j) (budget : d ≤ 21*p) :
    (Marked (nextRoots T hn) A p I (j+20) → Marked (nextRoots T hn) B p I' j) ∧
    (Marked (nextRoots T hn) B p I' (j+20) → Marked (nextRoots T hn) A p I j) := by
  obtain ⟨old,now⟩ := ed.bars sel hn
  have mult := Nat.mul_le_mul_right p big
  constructor
  · intro h
    have size := h.width
    rw [Nat.add_mul] at size
    apply h.pay_front after old lt keep.same (take_prefix keep.full keep.same)
    have := (before.contact old lt).1
    exact (ed.loss_left sel before after keep.same (by omega)).le
  · intro h
    have size := h.width
    rw [Nat.add_mul] at size
    have gain := keep.gain
    apply h.pay_front before now lt' keep.same.symm (take_prefix keep.full.symm keep.same.symm)
    exact (ed.gain_left sel before after lt keep.same (by omega)).le

theorem slide_back {I' J' : Span} (ed : Square.Side T D q A B J J') (sel : D.Rel = Selection.nextRel T k)
    (before : Bar (nextRoots T hn) A p I) (after : Bar (nextRoots T hn) B p I')
    (lt : J.start < I.start) (lt' : J'.start < I'.start) (keep : Back p d A B I I')
    (big : 45 ≤ j) (budget : d ≤ 21*p) :
    (Marked (nextRoots T hn) A p I (j+20) → Marked (nextRoots T hn) B p I' j) ∧
    (Marked (nextRoots T hn) B p I' (j+20) → Marked (nextRoots T hn) A p I j) := by
  obtain ⟨old,now⟩ := ed.bars sel hn
  obtain ⟨left,right⟩ := slide_front (ed.mirror sel) sel (before.mirror sel) (after.mirror sel)
    ((Marked.reflect_lt old before).mpr lt) ((Marked.reflect_lt now after).mpr lt') keep big budget
  exact ⟨fun h => unmirror after (by omega) (left (h.mirror (by omega) (before.mirror sel))),
    fun h => unmirror before (by omega) (right (h.mirror (by omega) (after.mirror sel)))⟩

end Marked
end Burnside253.Paths.Track
end

-- Burnside253/CornerReserve
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! Charge an actual intersection to each end of a central bar.
After a turn the charge on that side has been spent. Before the turn
the same charge is the reserve against deletion. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
variable {m n k N i j t : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n} {F : Roots (Fin m × Bool)}
    {A B : Config m} {p : ℕ → ℕ} {s : Finset ℕ}

theorem touch_right (hj : On N j) (hr : On N (j+1)) :
    touch N A j = (A.s j).contact (A.s (j+1)) := by
  rw [touch,ite_eq_left (And.intro hj hr)]

theorem touch_left (hj : On N j) (hl : On N (j-1)) :
    touch N A (j-1) = (A.s (j-1)).contact (A.s j) := by
  have eq := Nat.sub_add_cancel hj.1
  have on : On N (j-1+1) := eq.symm ▸ hj
  rw [touch_right hl on,eq]

theorem Ordered.touches (ord : Ordered F N p A) (hj : On N j) :
    touch N A (j-1) < 11*p j ∧ touch N A j < 11*p j := by
  have pos := (ord.bar j hj).pos
  constructor
  · by_cases hl : On N (j-1)
    · rw [touch_left hj hl]
      exact ((ord.bar _ hl).contact (ord.bar _ hj) (ord.lt _ _ hl hj (by have := hj.1;omega))).2
    · simp only [touch,hl,false_and,ite_false];omega
  · by_cases hr : On N (j+1)
    · rw [touch_right hj hr]
      exact ((ord.bar _ hj).contact (ord.bar _ hr) (ord.lt _ _ hj hr (by omega))).1
    · simp only [touch,hr,and_false,ite_false];omega

theorem small_sum {q r : ℕ} {I J : Span} {W : Wd m} (h : Bar F W q I)
    (b : Bar F W r J) (lt : I.start < J.start) : I.contact J < q+r := by
  have early := h.order b lt
  obtain ⟨_,x,cx,rfl,rx⟩ := h
  obtain ⟨_,y,cy,rfl,ry⟩ := b
  have := rx.ordered_overlap ry cx cy lt early
  have := x.pos
  have := y.pos
  unfold Span.contact
  omega

theorem Ordered.saving (ord : Ordered F N p A) (hj : On N j) (small : HasSmall N p j) :
    (On N (j-1) ∧ p (j-1) ≤ p j ∧ touch N A (j-1) < 2*p j) ∨
    (On N (j+1) ∧ p (j+1) ≤ p j ∧ touch N A j < 2*p j) := by
  rcases small with ⟨hl,le⟩|⟨hr,le⟩
  · left
    refine ⟨hl,le,?_⟩
    rw [touch_left hj hl]
    have := small_sum (ord.bar _ hl) (ord.bar _ hj) (ord.lt _ _ hl hj (by have := hj.1; omega))
    omega
  · right
    refine ⟨hr,le,?_⟩
    rw [touch_right hj hr]
    have := small_sum (ord.bar _ hj) (ord.bar _ hr) (ord.lt _ _ hj hr (by omega))
    omega

theorem allowance_case (N : ℕ) (p : ℕ → ℕ) (i : ℕ)
    (extra : ¬allowance N p i ≤ edgeCredit N i (p i)) :
    HasSmall N p i ∧ allowance N p i = 7*p i ∧ edgeCredit N i (p i) = 0 := by
  unfold allowance at *
  have sm : HasSmall N p i := by
    by_contra neg
    simp [neg] at extra
  rw [ite_eq_left sm] at *
  refine ⟨sm,by omega,?_⟩
  unfold edgeCredit at *
  split_ifs at * <;> omega

theorem Ordered.joint (ord : Ordered F N p A) (hj : On N j)
    (wide : t*p j + 10*p j ≤ (A.s j).width) :
    t*p j + touch N A (j-1) + touch N A j < (A.s j).width + 11*p j := by
  obtain ⟨a,b⟩ := ord.touches hj
  by_cases hl : On N (j-1)
  swap
  · have : touch N A (j-1) = 0 := by simp [touch,hl]
    omega
  by_cases hr : On N (j+1)
  swap
  · have : touch N A j = 0 := by simp [touch,hr]
    omega
  rw [touch_left hj hl,touch_right hj hr]
  exact (ord.bar _ hl).contacts (ord.bar _ hj) (ord.bar _ hr)
    (ord.lt _ _ hl hj (by have := hj.1;omega)) (ord.lt _ _ hj hr (by omega)) wide

theorem Ordered.spent_le (ord : Ordered F N p A) (jOn : On N j) :
    spent N A s j (p j) ≤ debt s j (p j) := by
  have := ord.touches jOn
  unfold spent debt
  split_ifs <;> omega

theorem ordered_rich {u : Square.Label m} {X : Wd m} (mem : u ∈ Marks.all F.family X) :
    Square.Rich F X u.line.p (Square.span u) := by
  have g := Marks.mem_iff.mp mem
  have e : (Square.span u).stop = u.stop := by
    have := g.run.order
    simp only [Square.span,Span.stop,Marks.Mark.width]; omega
  refine ⟨u.line,g.current,rfl,?_,?_⟩
  · rw [e];exact g.run
  · rw [e];exact g.rich45

theorem Ordered.start_room (ord : Ordered F N p A) (hj : On N j)
    (reg : Square.Rich F A.w (p j) (A.s j))
    (safe : Marked F A.w (p j) (A.s j) 50 ∨ Discount N A ∅ j (p j)) :
    10*p j + remaining N A ∅ j (p j) ≤ (A.s j).width := by
  rcases safe with full|cold
  swap
  · have small := cold
    obtain ⟨x,cx,px,rx,a,lo,hi,clean⟩ := reg
    have l : touch N A (j-1) + (A.s j).start ≤ a + 10*p j := by
      by_cases hl : On N (j-1)
      · rw [touch_left hj hl]
        have left := ord.bar _ hl
        have lt := ord.lt _ _ hl hj (by have := hj.1;omega)
        have stop := left.order (ord.bar _ hj) lt
        obtain ⟨_,y,cy,_,ry⟩ := left
        by_cases inter : (A.s j).start ≤ (A.s (j-1)).stop
        · have hit := rx.common ry.toReads (l:=(A.s j).start) (r:=(A.s (j-1)).stop)
            le_rfl lt.le stop.le le_rfl
          have := hit.clean_left cx cy (ry.distinct rx lt stop inter).symm lo clean
          unfold Span.contact;omega
        unfold Span.contact;omega
      · simp only [touch,hl,false_and,ite_false]
        omega
    have r : touch N A j + a + 35*p j ≤ (A.s j).stop := by
      by_cases hr : On N (j+1)
      · rw [touch_right hj hr]
        have right := ord.bar _ hr
        have lt := ord.lt _ _ hj hr (by omega)
        have stop := (ord.bar _ hj).order right lt
        obtain ⟨_,y,cy,_,ry⟩ := right
        by_cases inter : (A.s (j+1)).start ≤ (A.s j).stop
        · have hit := rx.common ry.toReads (l:=(A.s (j+1)).start) (r:=(A.s j).stop)
            lt.le le_rfl le_rfl stop.le
          have ck := (x.clean_mul a 45).mpr clean
          have := hit.clean_right cx cy (rx.distinct ry lt stop inter)
            (by omega) ck
          unfold Span.contact;omega
        unfold Span.contact;omega
      · simp only [touch,hr,and_false,ite_false]
        omega
    simp only [remaining,Finset.notMem_empty,ite_false]
    unfold Discount at small
    unfold Span.stop at r hi
    unfold charge;split_ifs <;> omega
  obtain ⟨x,cx,px,rx,a,lo,hi,clean⟩ := full
  have l : touch N A (j-1) + (A.s j).start ≤ a + 10*p j := by
    by_cases hl : On N (j-1)
    · rw [touch_left hj hl]
      have left := ord.bar _ hl
      have lt := ord.lt _ _ hl hj (by have := hj.1;omega)
      have stop := left.order (ord.bar _ hj) lt
      obtain ⟨_,y,cy,_,ry⟩ := left
      by_cases inter : (A.s j).start ≤ (A.s (j-1)).stop
      · have hit := rx.common ry.toReads (l:=(A.s j).start) (r:=(A.s (j-1)).stop)
          le_rfl lt.le stop.le le_rfl
        have := hit.clean_left cx cy (ry.distinct rx lt stop inter).symm lo clean
        unfold Span.contact;omega
      unfold Span.contact;omega
    · simp only [touch,hl,false_and,ite_false]
      omega
  have r : touch N A j + a + 40*p j ≤ (A.s j).stop := by
    by_cases hr : On N (j+1)
    · rw [touch_right hj hr]
      have right := ord.bar _ hr
      have lt := ord.lt _ _ hj hr (by omega)
      have stop := (ord.bar _ hj).order right lt
      obtain ⟨_,y,cy,_,ry⟩ := right
      by_cases inter : (A.s (j+1)).start ≤ (A.s j).stop
      · have hit := rx.common ry.toReads (l:=(A.s (j+1)).start) (r:=(A.s j).stop)
          lt.le le_rfl le_rfl stop.le
        have ck := (x.clean_mul a 50).mpr clean
        have := hit.clean_right cx cy (rx.distinct ry lt stop inter)
          (by omega) ck
        unfold Span.contact;omega
      unfold Span.contact;omega
    · simp only [touch,hr,and_false,ite_false]
      omega
  simp only [remaining,Finset.notMem_empty,ite_false]
  have := charge_le (p j) (touch N A (j-1))
  have := charge_le (p j) (touch N A j)
  unfold Span.stop at hi r
  omega

theorem Ordered.start_stamp (_ord : Ordered F N p A) (_hj : On N j)
    (reg : Square.Rich F A.w (p j) (A.s j))
    (safe : Marked F A.w (p j) (A.s j) 50 ∨ Discount N A ∅ j (p j)) :
    Marked F A.w (p j) (A.s j) (due N A ∅ j (p j)) := by
  by_cases cold : Discount N A ∅ j (p j)
  · simp [due,cold,unpaid]
    obtain ⟨x,c,p',r,a,l,u,cl⟩ := reg
    exact ⟨x,c,p',r,a,l,by omega,cl⟩
  simpa [due,cold] using safe.resolve_right cold

theorem Reserve.start_band {q : ℕ} (bound : q+144 ≤ n) (ord : Ordered F N p A)
    (lower : ∀ j, On N j → Square.Rich F A.w (p j) (A.s j))
    (seed : SafeSeed F N p A)
    (upper : ∀ j, On N j → 2*(A.s j).width ≤ (n+q)*p j) :
    Reserve n N p ∅ A := by
  constructor
  · intro j hj
    simpa [debt] using (lower j hj).width
  · intro j hj _
    have := Nat.mul_le_mul_right (p j) bound
    have hi := upper j hj
    rw [Nat.add_mul] at hi this
    omega
  · intro j hj; simpa using ord.start_room hj (lower j hj) (seed j hj)
  · intro j hj _ G ord'
    exact (ord.start_stamp hj (lower j hj) (seed j hj)).reroot (ord'.bar j hj)
  · simp

theorem Reserve.start (bound : 227 ≤ n) (ord : Ordered F N p A)
    (lower : ∀ j, On N j → Square.Rich F A.w (p j) (A.s j))
    (seed : SafeSeed F N p A)
    (upper : ∀ j, On N j → 2*(A.s j).width ≤ (n+83)*p j) :
    Reserve n N p ∅ A :=
  Reserve.start_band (q:=83) bound ord lower seed upper

/-- This is the key room estimate at 227, with no exceptional periods. -/
theorem Reserve.turn_room (h : Reserve n N p s A) (ord : Ordered F N p A)
    (hj : On N j) (fresh : j ∉ s) :
    (A.s j).width + 31*p j < n*p j := by
  have cap := h.high j hj fresh
  by_cases standard : allowance N p j ≤ edgeCredit N j (p j)
  swap
  · obtain ⟨sm,al,_⟩ := allowance_case N p j standard
    rw [al] at cap
    have limits := ord.touches hj
    have z := ord.saving hj sm
    unfold spent at cap
    split_ifs at cap <;> omega
  have cap : (A.s j).width + 72*p j ≤ n*p j + spent N A s j (p j) + edgeCredit N j (p j) := by omega
  have sum : (A.s j).width + 52*p j ≤ n*p j + touch N A (j-1) + touch N A j := by
    have l : j-1 ∈ s → On N (j-1) := h.inside _
    have r : j+1 ∈ s → On N (j+1) := h.inside _
    unfold spent edgeCredit at cap
    split_ifs at cap <;> grind
  have size := h.keep j hj
  rw [if_neg fresh] at size
  have := ord.touches hj
  have hd : 41 ≤ n := by
    by_contra! bad
    have := Nat.mul_le_mul_right (p j) (show n ≤ 40 by omega)
    omega
  have eq : (n-41)*p j + 41*p j = n*p j := by
    rw [← Nat.add_mul,Nat.sub_add_cancel hd]
  by_contra! bad
  have := ord.joint (t:=n-41) hj (by omega)
  omega

theorem Reserve.beside (h : Reserve n N p s A) (hj : On N j) (hi : On N i) (fresh : i ∉ s)
    (near : j+1 = i ∨ i+1 = j) : 25*p j ≤ (A.s j).width ∧
      (j ∉ s → 25*p j ≤ (A.s j).width) := by
  by_cases own : j ∈ s
  swap
  · exact ⟨h.fresh_beside hj own fresh near, fun _ => h.fresh_beside hj own fresh near⟩
  have low := h.low j hj
  rw [if_pos own,if_pos own] at low
  have l : j-1 ∈ s → On N (j-1) := h.inside _
  have r : j+1 ∈ s → On N (j+1) := h.inside _
  have hk := h.keep j hj
  simp only [remaining,if_pos own,Nat.zero_max] at hk
  unfold debt edgeCredit at low
  rcases near with eq|eq
  · rw [eq,ite_eq_right fresh] at low
    split_ifs at low hk <;> grind
  · rw [show j-1=i by omega,ite_eq_right fresh] at low
    split_ifs at low hk <;> grind

theorem Reserve.center_keep (h : Reserve n N p s A) (sel : D.Rel = Selection.nextRel T k)
    (old : Ordered (nextRoots T hn) N p A) (now : Ordered (nextRoots T hn) N p B)
    (hi : On N i) (fresh : i ∉ s)
    (ed : Square.Side T D (p i) A.w B.w (A.s i) (B.s i))
    (pay : 51*p i + 2 ≤ (B.s i).width + debt s i (p i) + edgeCredit N i (p i)) :
    11*p i + remaining N B (insert i s) i (p i) ≤ (B.s i).width := by
  have newWide : 11*p i ≤ (B.s i).width := by
    obtain ⟨L,U,R,a,S,X,G,Y,t,g,e,_,_,_,_,_,w⟩ := ed
    rw [w,e]; exact (t.cost sel g).2.2.1
  have cap := h.high i hi fresh
  have total := (ed.cost sel).1
  have pos := hi.1
  have right := now.touches hi
  have before := old.touches hi
  by_cases standard : allowance N p i ≤ edgeCredit N i (p i)
  swap
  · obtain ⟨sm,al,edge0⟩ := allowance_case N p i standard
    rw [al] at cap
    have next := now.saving hi sm
    have big := newWide
    simp only [remaining,Finset.mem_insert,eq_self_iff_true,true_or,ite_true,Nat.zero_max,show i-1 ≠ i by omega,show i+1 ≠ i by omega,false_or]
    rw [edge0] at pay
    by_cases l : i-1 ∈ s
    · by_cases r : i+1 ∈ s
      · simp [l,r]; exact big
      simp only [l,r,spent,debt,ite_true,ite_false] at cap pay ⊢
      by_cases smallL : p (i-1) ≤ p i
      · have hl := h.inside _ l
        have contact := small_sum (old.bar _ hl) (old.bar _ hi)
          (old.lt _ _ hl hi (by omega))
        rw [touch_left hi hl] at cap
        omega
      omega
    by_cases r : i+1 ∈ s
    · simp only [l,r,spent,debt,ite_true,ite_false] at cap pay ⊢
      by_cases smallR : p (i+1) ≤ p i
      · have hr := h.inside _ r
        have contact := small_sum (old.bar _ hi) (old.bar _ hr)
          (old.lt _ _ hi hr (by omega))
        rw [touch_right hi hr] at cap
        omega
      omega
    simp only [l,r,debt,ite_true,ite_false] at pay ⊢
    omega
  have cap : (A.s i).width + 72*p i ≤ n*p i + spent N A s i (p i) + edgeCredit N i (p i) := by omega
  have both : 11*p i ≤ (B.s i).width := newWide
  simp only [remaining,Finset.mem_insert,eq_self_iff_true,true_or,ite_true,Nat.zero_max,show i-1 ≠ i by omega,show i+1 ≠ i by omega,false_or]
  unfold spent edgeCredit at cap
  by_cases left : i-1 ∈ s
  · by_cases rgt : i+1 ∈ s
    · simpa [left,rgt] using both
    simp only [ite_eq_left left,ite_eq_right rgt] at cap ⊢
    have hl := h.inside _ left
    rw [ite_eq_left hl] at cap
    by_cases hr : On N (i+1)
    swap
    · have : touch N B i = 0 := by simp [touch,hr]
      rw [ite_eq_right hr] at cap
      omega
    rw [ite_eq_left hr] at cap
    have mixed := ed.mixed_left sel (old.bar _ hl) (now.bar _ hr)
      (old.lt _ _ hl hi (by omega)) (now.lt _ _ hi hr (by omega))
      (by rw [← touch_left hi hl];omega)
    rw [← touch_right hi hr] at mixed
    omega
  · by_cases rgt : i+1 ∈ s
    · simp only [ite_eq_right left,ite_eq_left rgt] at cap ⊢
      have hr := h.inside _ rgt
      rw [ite_eq_left hr] at cap
      by_cases hl : On N (i-1)
      swap
      · have : touch N B (i-1) = 0 := by simp [touch,hl]
        rw [ite_eq_right hl] at cap
        omega
      rw [ite_eq_left hl] at cap
      have mixed := ed.mixed_right sel (old.bar _ hr) (now.bar _ hl)
        (old.lt _ _ hi hr (by omega)) (now.lt _ _ hl hi (by omega))
        (by rw [← touch_right hi hr];omega)
      rw [← touch_left hi hl] at mixed
      omega
    simp only [ite_eq_right left,ite_eq_right rgt] at cap ⊢
    by_cases hl : On N (i-1)
    swap
    · have : touch N B (i-1) = 0 := by simp [touch,hl]
      rw [ite_eq_right hl] at cap
      by_cases hr : On N (i+1)
      · rw [ite_eq_left hr] at cap;omega
      · have : touch N B i = 0 := by simp [touch,hr]
        rw [ite_eq_right hr] at cap;omega
    rw [ite_eq_left hl] at cap
    by_cases hr : On N (i+1)
    swap
    · have : touch N B i = 0 := by simp [touch,hr]
      rw [ite_eq_right hr] at cap
      omega
    rw [ite_eq_left hr] at cap
    have := now.joint (t:=42) hi (by omega)
    omega

end Burnside253.Paths.Track
end
