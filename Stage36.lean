module
public import Stage12
public import Stage19
public import Stage20
public import Stage21
public import Stage22
public import Stage28
public import Stage32
public import Stage33
public import Stage34

@[expose] public section

-- Burnside253/ClearArm
section
-- SPDX-License-Identifier: GPL-3.0-only




/-! Two separators in a common prefix. If neither of the two initial
markings meets their interval, the entire list to their left is off. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Square (Span Bar)
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k N M j i s t l : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p q : ℕ → ℕ} {O Y : Config m} {A B : Chain}
    {g : Cube T (withRoots T) one N p O} {f : Cube T (withRoots T) one M q Y}
    {P Q U V X a b : Wd m}

private theorem marked_at {D : Roots (Fin m × Bool)} (ix : Index D N p O)
    (on : On N i) : Marks.marked D.family O.w (O.s i).start (O.s i).stop := by
  obtain ⟨u,hit,h,_⟩ := ix.label on
  rw [h]
  exact ⟨u,hit,rfl,(Nat.add_sub_of_le (Marks.mem_iff.mp hit).run.order).symm⟩

namespace Records

theorem clear_prefix (h : Records g A) (hf : Records f B)
    (ix : Index (nextRoots T one) N p O) (iy : Index (nextRoots T one) M q Y)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (tf : ∀ j, live B j → (entry B j).tie = f.priority listCode j)
    (fixed : Incoming.ZeroTest B n)
    [Forward ix (P++ten a++Q++ten b).length] [Forward iy (P++ten a++Q++ten b).length]
    (ex : O.w = P++ten a++Q++ten b++U) (ey : Y.w = P++ten a++Q++ten b++V)
    (ha : Selection.Root T k a) (hb : Selection.Root T k b)
    (clear : ∀ j, On N j → (O.s j).start < (P++ten a++Q++ten b).length →
      (O.s j).stop ≤ P.length)
    (clear' : ∀ j, On M j → (Y.s j).start < (P++ten a++Q++ten b).length →
      (Y.s j).stop ≤ P.length)
    (on : On N i) (before : (O.s i).start < (P++ten a++Q++ten b).length) :
    Incoming.solve A n i = false := by
  classical
  let H := P++ten a++Q++ten b
  have sep : P.length < H.length := by
    have := ha.prim.length_pos
    simp only [H,List.length_append,ten,length_flatten_replicate]
    omega
  let ok j := On N j ∧ (O.s j).start < H.length
  let u := Nat.findGreatest ok N
  have le : i ≤ u := by
    by_contra! bad
    exact Nat.findGreatest_is_greatest (P:=ok) bad on.2 ⟨on,before⟩
  have last : ok u := Nat.findGreatest_of_ne_zero (P:=ok) (n:=N) rfl
    (on.1.trans_le le).ne'
  have cut := clear u last.1 last.2
  have endp := cut.trans_lt sep
  have after : On N (u+1) → H.length ≤ (O.s (u+1)).start := by
    intro yes
    by_contra! bad
    exact Nat.findGreatest_is_greatest (P:=ok) (Nat.lt_succ_self u) yes.2 ⟨yes,bad⟩
  have after' : On M (u+1) → H.length ≤ (Y.s (u+1)).start := by
    intro yes
    by_contra! bad
    have stop := (clear' _ yes bad).trans_lt sep
    obtain ⟨yes',same,_⟩ := iy.prefix_site ix ey ex yes stop
    exact bad.not_ge (by rw [same];exact after yes')
  have mks (j : ℕ) (lo : 0 < j) (hi : j ≤ u) :=
    ix.prefix_sites iy ex ey last.1 endp j ⟨lo,hi.trans last.1.2⟩ hi
  have pref := h.prefix_match hf ix iy ex ey last.1 endp tg tf
  obtain ⟨same,flat,tie⟩ := h.barrier_entry hf last.1 (mks u last.1.1 le_rfl).1 ex ey
    ha hb cut after after' (fun j lo hi => (mks j lo hi).2) tg tf
  have quiet : Descending.silent A u true := by
    by_cases yes : On N (u+1)
    · exact (h.silent_pair last.1 yes ex ha hb cut (after yes)).1
    exact .inl fun z => yes (h.isOn.mp z)
  apply Incoming.segment_zero pref.lastA _ (.inl quiet) on.1 le
  intro j lo hi
  exact (pref.flat_step h.force_valid hf.force_valid (by rw [same]) (pref.paid_flat same flat) flat
    (fun a b c _ _ _ => tie a b c) lo hi).trans (fixed _ (pref.liveB lo hi))

end Records


private theorem split_at_ten {y : Line (Fin m × Bool)}
    (hy : (nextRoots T one).family.current y) (rd : Reads X y s (s+10*y.p)) :
    ∃ a, Selection.Root T k a ∧ a.length = y.p ∧
      X.take (s+10*y.p) = X.take s ++ ten a := by
  obtain ⟨a,h,r,rfl⟩ := hy
  change Selection.Root T k a at h
  change Reads X _ s (s+10*a.length) at rd
  let R := Transport.part X s (s+10*a.length)
  have size : R.length = 10*a.length := by
    unfold R
    rw [Transport.size rd.bound,Nat.add_sub_cancel_left]
  have fr : FracPower a R := by
    apply fracPower_of_letters h.prim.length_pos (ρ:=r+s)
    intro i hi
    rw [size] at hi
    unfold R
    rw [Transport.part,Nat.add_sub_cancel_left,List.getElem?_take_of_lt hi,List.getElem?_drop,
      rd.at_pos _ (by omega) (by omega),lineOf_pw,Nat.add_assoc]
  obtain ⟨j,e⟩ := Sec72.eq_rotate_pow_of_frac fr size
  refine ⟨_,h.rotate one le_rfl j,List.length_rotate a j,?_⟩
  change X.take (s+10*a.length) = X.take s ++ (List.replicate 10 (a.rotate j)).flatten
  rw [← e,Transport.take_eq X (Nat.le_add_right s (10*a.length)) le_rfl,
    Nat.add_sub_cancel_left]
  change X.take s ++ R.take (10*a.length) = X.take s ++ R
  rw [← size,List.take_length]


def eitherMark {α : Type} (D : Roots α) (O X : List α) (a b : ℕ) : Prop :=
  Marks.marked D.family O a b ∨ Marks.marked D.family X a b

theorem Records.active_copy [st : Stable T] (h : Records g A) (ix : Index (nextRoots T one) N p O)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (hf : Records f B) (iy : Index (nextRoots T one) M q Y)
    (tf : ∀ j, live B j → (entry B j).tie = f.priority listCode j)
    (w : Y.w = O.w) (on : i ∈ active N (Incoming.solve A n)) :
    ∃ j, j ∈ active M (Incoming.solve B n) ∧ O.s i = Y.s j ∧ p i = q j := by
  have c : Contact g f zero := ⟨by rw [g.start];exact w.symm⟩
  have ga := h.force_valid
  have gb := hf.force_valid
  have pin := c.pin_left208 h ga iy st.mix (by have := st.lb;omega)
  have pin' := c.edge_right208 st.mix ix hf st.lb
  have same := c.edge_sync h hf pin pin' listCode_injective st.ho st.hs st.hk tg tf
  obtain ⟨hi,bit⟩ := mem_active.mp on
  by_cases hmatch : ∃ j, MatchSites N M (g.v zero) Y i j
  · obtain ⟨j,hit⟩ := hmatch
    have eq := same.solve_eq (ga.relabel zero) gb hit
    rw [ga.relabel_solve zero (h.isOn.mpr hit.1)] at eq
    refine ⟨j,mem_active.mpr ⟨hit.2.1,eq.symm.trans bit⟩,?_⟩
    have e := hit.span_period (g.valid _).toOrdered f.pin_start c.word
    rwa [g.start] at e
  push Not at hmatch
  have e := (pin i (((Incoming.relabel_mirror A zero).places i).mpr (h.isOn.mpr hi)) hmatch).1
  rw [ga.relabel_solve zero (h.isOn.mpr hi)] at e
  exact Bool.noConfusion (bit.symm.trans e)

theorem Records.clear_left [Burnside253.Paths.Hub.Stable T] (h : Records g A) (ix : Index (nextRoots T one) N p O)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (fixed : X ∈ Decided.fixedWords T) (pre : U <+: X) (src : U <+: O.w)
    (on : i ∈ active N (Incoming.solve A n)) (early : (O.s i).start ≤ l) :
    PairClear (nextRoots T one) O.w l U.length (eitherMark (nextRoots T one) O.w X) := by
  have band := (Computed.make g ix h tg).input (by have := Stable.lb (T:=T);omega)
  obtain ⟨N',p',O',A',g',ix',word,h',tg',front⟩ := flex_front (hn:=one) (by have := Stable.lb (T:=T);omega) band
  obtain ⟨i',on',span,per⟩ := h.active_copy ix tg h' ix' tg' word on
  obtain ⟨M,q,Y,B,f,iy,word',hf,tf,forward,test⟩ := front_fixed one fixed
  rw [←word'] at pre ⊢
  rw [←word] at src ⊢
  rw [span] at early
  intro y z a b cy cz lo mid hi r₁ r₂
  obtain ⟨v,hv,pv,e₁⟩ := split_at_ten cy r₁
  obtain ⟨w,hw,pw,e₂⟩ := split_at_ten cz r₂
  let P := O'.w.take a
  let Q := (Transport.part O'.w (a+10*y.p) b).take (b-(a+10*y.p))
  let H := P++ten v++Q++ten w
  have text : O'.w.take (b+10*z.p) = H := by
    rw [e₂,Transport.take_eq O'.w mid le_rfl,e₁]
  have st : P.length = a := by
    have := r₂.bound
    rw [show P = O'.w.take a from rfl,List.length_take,Nat.min_eq_left (by omega)]
  have en : H.length = b+10*z.p := by
    rw [← text,List.length_take,Nat.min_eq_left r₂.bound]
  have inside : H <+: U := by
    apply List.prefix_iff_eq_take.mpr
    rw [List.prefix_iff_eq_take.mp src,en,List.take_take,Nat.min_eq_left hi,text]
  obtain ⟨R,ex⟩ := inside.trans src
  obtain ⟨S,ey⟩ := inside.trans pre
  obtain ⟨here,bit⟩ := mem_active.mp on'
  by_contra miss
  have off : Incoming.solve A' n i' = false := by
    haveI := front H.length
    haveI := forward H.length
    apply h'.clear_prefix hf ix' iy tg' tf test (P:=P) (Q:=Q) ex.symm ey.symm hv hw _ _ here
    · exact lt_of_le_of_lt early (show l < H.length by have := z.pos;omega)
    · intro j hj lt
      by_contra! bad
      exact miss ⟨_,_,.inl (marked_at ix' hj),lt.trans_eq en,st ▸ bad⟩
    · intro j hj lt
      by_contra! bad
      exact miss ⟨_,_,.inr (marked_at iy hj),lt.trans_eq en,st ▸ bad⟩
  exact Bool.noConfusion (off.symm.trans bit)

end Burnside253.Paths.Track
end

-- Burnside253/ClearArmCopy
section
-- SPDX-License-Identifier: GPL-3.0-only




/-! Project mark intervals to retained substrings. A projected mark
strictly inside the copy stays maximal and keeps its clean phase. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Square (Span Bar)
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k N j i s l r : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p : ℕ → ℕ} {O : Config m} {A : Chain}
    {g : Cube T (withRoots T) one N p O}
    {F G U W X Z : Wd m}

section
variable {α : Type} {D : Roots α} {P Q : List α} {a b u v : ℕ} {x : Line α}

private theorem move_read (cy : D.family.current x) (rd : Reads P x a b)
    (lo : l ≤ a) (hi : b ≤ r) (fits : s+(r-l) ≤ Q.length)
    (same : ∀ j, j < r-l → P[l+j]? = Q[s+j]?) :
    ∃ z, D.family.current z ∧ z.p=x.p ∧ Reads Q z (s+(a-l)) (s+(b-l)) := by
  have := rd.order
  obtain ⟨z,cz,pz,az⟩ := D.translate cy l s
  refine ⟨z,cz,pz,by omega,by omega,?_⟩
  intro i li ri
  have e := same (i-s) (by omega)
  have f := az (i-s)
  rw [Nat.add_sub_of_le (show s ≤ i by omega)] at e f
  rw [← e,f,rd.at_pos _ (by omega) (by omega)]

def armMark (D : Roots α) (Z : List α) (l r a b : ℕ) : Prop :=
  l ≤ a ∧ a < b ∧ b ≤ r ∧ ∃ z, D.family.current z ∧
    (l < a → b < r → Marks.marked D.family Z a b) ∧ Reads Z z a b

private theorem project_mark (mk : Marks.marked D.family P a b)
    (low : l ≤ u) (high : v ≤ r) (uv : u < v) (hit : a < v) (meet : u < b)
    (fits : s+(r-l) ≤ Q.length) (same : ∀ j, j < r-l → P[l+j]? = Q[s+j]?) :
    ∃ L R, armMark D Q s (s+(r-l)) L R ∧ L < s+(v-l) ∧ s+(u-l) < R := by
  obtain ⟨z,mem,rfl,rfl⟩ := mk
  have good := Marks.mem_iff.mp mem
  have := good.long
  have := z.line.pos
  have rd := good.run.toReads.restrict (a:=max l z.start) (b:=min r z.stop)
    (by omega) (by omega) (by omega)
  obtain ⟨y,cy,py,ry⟩ := move_read good.current rd (by omega) (by omega) fits same
  refine ⟨_,_,⟨by omega,by omega,by omega,y,cy,?_,ry⟩,by omega,by omega⟩
  intro ilo ihi
  have la : l < z.start := by omega
  have br : z.stop < r := by omega
  rw [Nat.max_eq_right la.le,Nat.min_eq_right br.le]
  exact copy_inside ⟨z,mem,rfl,rfl⟩ la br fits same
end


private theorem eq_subscript {α : Type} {P Q : List α} {i : ℕ} (sub : P <+: Q) (hi : i < P.length) :
    Q[i]? = P[i]? := by
  obtain ⟨R,eq⟩ := sub
  rw [←eq,List.getElem?_append_left hi]

theorem Records.copy_pair [Burnside253.Paths.Hub.Stable T] (h : Records g A) (ix : Index (nextRoots T one) N p O)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (fixed : X ∈ Decided.fixedWords T) (pre : U <+: X) (src : U <+: O.w)
    (on : i ∈ active N (Incoming.solve A n)) (early : (O.s i).start ≤ s)
    (fits : s+(r-l) ≤ U.length) (bound : r ≤ Z.length)
    (same : ∀ j, j < r-l → Z[l+j]? = O.w[s+j]?) :
    PairClear (nextRoots T one) Z l r (armMark (nextRoots T one) Z l r) := by
  have hdr := h.clear_left ix tg fixed pre src on early
  intro x y a b cx cy lo mid hi rx ry
  obtain ⟨x',cx',px',rx'⟩ := move_read cx rx lo (by omega) (fits.trans src.length_le) same
  obtain ⟨y',cy',py',ry'⟩ := move_read cy ry (by omega) hi (fits.trans src.length_le) same
  have vx := x.pos
  have vy := y.pos
  rw [show s+(a+10*x.p-l) = s+(a-l)+10*x'.p by omega] at rx'
  rw [show s+(b+10*y.p-l) = s+(b-l)+10*y'.p by omega] at ry'
  obtain ⟨L,R,mk,lm,rm⟩ := hdr _ _ _ _ cx' cy' (by omega) (by omega) (by omega) rx' ry'
  have work {P} (pf : U <+: P) (m : Marks.marked (nextRoots T one).family P L R) :
      ∃ H J, armMark (nextRoots T one) Z l r H J ∧ H < b+10*y.p ∧ a < J := by
    have sub (j) (hj : j < s+(r-l)-s) : P[s+j]? = Z[l+j]? := by
      rw [same j (by omega),eq_subscript pf (by omega),eq_subscript src (by omega)]
    have out := project_mark (l:=s) (r:=s+(r-l)) (s:=l) m
      (by omega) (by omega) (by omega) lm rm (by omega) sub
    rwa [show l+(s+(r-l)-s) = r by omega,
      show l+(s+(b-l)+10*y'.p-s)=b+10*y.p by omega,
      show l+(s+(a-l)-s)=a by omega] at out
  exact mk.elim (work src) (work pre)


theorem Records.copy_left [Burnside253.Paths.Hub.Stable T] (h : Records g A) (ix : Index (nextRoots T one) N p O)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (fixed : X ∈ Decided.fixedWords T) (pre : U <+: X) (src : U <+: O.w)
    (on : i ∈ active N (Incoming.solve A n)) (early : (O.s i).start ≤ s)
    (fits : s+(r-l) ≤ U.length) (bound : r ≤ Z.length)
    (same : ∀ j, j < r-l → Z[l+j]? = O.w[s+j]?)
    (stream : Stream53 T one W) (eq : Z = F++ten W++G)
    (low : F.length ≤ l) (high : r ≤ F.length+10*W.length) :
    ArmWords (nextRoots T one) Z l r 52 (armMark (nextRoots T one) Z l r) ∧
      PairClear (nextRoots T one) Z l r (armMark (nextRoots T one) Z l r) := by
  have pair := h.copy_pair ix tg fixed pre src on early fits bound same
  refine ⟨⟨?_,?_,pair.adjacent,fun _ _ mark => mark.2.1⟩,pair⟩
  · rintro L R ⟨hl,_,hr,z,cz,long,rd⟩ _ _
    rw [Nat.max_eq_right hl,Nat.min_eq_right hr]
    refine ⟨z,cz,?_,rd⟩
    intro late early
    obtain ⟨q,mq,sq,tq⟩ := long late early
    exact (stream.2 eq q mq (by omega) (by omega)).elim
  intro y cy a b lo hi rd
  obtain ⟨c,root,u,rfl⟩ := cy
  have cp := ((nextRoots T one).primitive _ root).length_pos
  change b < a+52*c.length
  by_cases pos : 0 < W.length
  · let P := Transport.part Z a b
    have size : P.length = b-a := Transport.size rd.bound
    have pc : FracPower c P := by
      apply fracPower_of_letters cp (ρ:=u+a)
      intro j hj
      rw [size] at hj
      unfold P
      rw [Transport.part,List.getElem?_take_of_lt hj,List.getElem?_drop,
        rd.at_pos _ (by omega) (by omega),lineOf_pw,Nat.add_assoc]
    have pw : FracPower W P := by
      apply fracPower_of_letters pos (ρ:=a-F.length)
      intro j hj
      rw [size] at hj
      unfold P
      rw [Transport.part,List.getElem?_take_of_lt hj,List.getElem?_drop,eq,
        show a+j = F.length+(a-F.length+j) by omega,
        at_middle F _ G (by rw [ten,length_flatten_replicate];omega),ten,
        Sec72.getElem?_pow (by omega)]
    have := stream.1 root pw pc
    omega
  omega

end Burnside253.Paths.Track
end

-- Burnside253/ClearArmThree
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! An unchanged arm cannot contain the interior of three consecutive
copies of a long maximal run. The arm is allowed to omit 21 periods
from its two outside copies. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Square (Span Bar)
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k N j i s l r c w a d B e f : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p : ℕ → ℕ} {O Y : Config m} {A : Chain}
    {g : Cube T (withRoots T) one N p O}
    {F G U W X Z : Wd m}

theorem arm_no_three {mark : ℕ → ℕ → Prop} {v : ℕ}
    (arm : ArmWords (nextRoots T one) Z (a+e) (a+2*v+B-f) 52 mark)
    (first : Bar (nextRoots T one) Z d ⟨a,B⟩) (middle : Bar (nextRoots T one) Z d ⟨a+v,B⟩)
    (last : Bar (nextRoots T one) Z d ⟨a+2*v,B⟩)
    (left : e ≤ 21*d) (right : f ≤ 21*d)
    (front : NoSpill (nextRoots T one) Z a B e)
    (back : NoSpill (nextRoots T one) (invRev Z) (Z.length-(a+2*v+B)) B f)
    (big : 22*d < B) (gap : B < v+d) : False := by
  have pos := first.pos
  have total : a+2*v+B ≤ Z.length := last.bound
  obtain ⟨_,x,cx,px,rx⟩ := first
  obtain ⟨_,y,cy,py,ry⟩ := middle
  obtain ⟨_,z,cz,pz,rz⟩ := last
  change Run Z x a (a+B) at rx
  change Run Z y (a+v) (a+v+B) at ry
  change Run Z z (a+2*v) (a+2*v+B) at rz
  let t := max (a+B) (a+v)
  have tb : a+B ≤ t := le_max_left _ _
  have tv : a+v ≤ t := le_max_right _ _
  have tu : t+20*y.p ≤ min (a+2*v) (a+v+B) := by unfold t;omega
  obtain ⟨L,R,mk,hL,hR⟩ := arm.clear _ cy t (by omega) (by omega)
    (ry.toReads.restrict tv (by omega) (by omega))
  obtain ⟨u,cu,extent,rd⟩ := arm.project L R mk (by omega) (by omega)
  by_cases low : L ≤ a+e
  · exact front _ cu (rd.restrict (by omega) (by omega) (by omega))
  by_cases high : a+2*v+B-f ≤ R
  · obtain ⟨z',cz',_,rev⟩ := reverse_read cu rd
    exact back _ cz' (rev.restrict (by omega) (by omega) (by omega))
  have long := extent (by omega) (by omega)
  have short := arm.short u cu _ _ (by omega) (by omega) rd
  omega


theorem Records.three_bound [Burnside253.Paths.Hub.Stable T] (h : Records g A) (ix : Index (nextRoots T one) N p O)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (fixed : X ∈ Decided.fixedWords T) (pre : U <+: X) (src : U <+: O.w)
    (stream : Stream53 T one W) (eq : Z = F++ten W++G)
    (on : i ∈ active N (Incoming.solve A n)) (early : (O.s i).start ≤ s)
    (first : Bar (nextRoots T one) Z d ⟨a,B⟩)
    (middle : Bar (nextRoots T one) Z d ⟨a+W.length,B⟩)
    (last : Bar (nextRoots T one) Z d ⟨a+2*W.length,B⟩)
    (lo : F.length < a) (hi : a+2*W.length+B < F.length+10*W.length)
    (left : e ≤ 21*d) (right : f ≤ 21*d)
    (front : NoSpill (nextRoots T one) Z a B e)
    (back : NoSpill (nextRoots T one) (invRev Z) (Z.length-(a+2*W.length+B)) B f)
    (big : 22*d < B) (gap : B < W.length+d)
    (same : ∀ t, t < 2*W.length+B-(e+f) → Z[a+e+t]? = O.w[s+t]?) :
    U.length < s+(2*W.length+B-(e+f)) := by
  by_contra! fit
  have pos := first.pos
  have bound := last.bound
  change a+2*W.length+B ≤ Z.length at bound
  have arm := h.copy_left (s:=s) (l:=a+e) (r:=a+2*W.length+B-f) ix tg fixed pre src
    on early (by omega) (by omega) (fun t th => same t (by omega)) stream eq
    (by omega) (by omega)
  exact arm_no_three arm.1 first middle last left right front back big gap

theorem Records.three_left [Burnside253.Paths.Hub.Stable T] (h : Records g A) (ix : Index (nextRoots T one) N p O)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (fixed : X ∈ Decided.fixedWords T) (pre : U <+: X) (src : U <+: O.w)
    (stream : Stream53 T one W) (eq : Y.w = F++ten W++G)
    (cp : ClearCopy O Y (active N (Incoming.solve A n)) j (a+e) w s)
    (on : i ∈ active N (Incoming.solve A n)) (before : i ≤ j)
    (first : Bar (nextRoots T one) Y.w d ⟨a,B⟩)
    (middle : Bar (nextRoots T one) Y.w d ⟨a+W.length,B⟩)
    (last : Bar (nextRoots T one) Y.w d ⟨a+2*W.length,B⟩)
    (lo : F.length < a) (hi : a+2*W.length+B < F.length+10*W.length)
    (left : e ≤ 21*d) (right : f ≤ 21*d)
    (front : NoSpill (nextRoots T one) Y.w a B e)
    (back : NoSpill (nextRoots T one) (invRev Y.w) (Y.w.length-(a+2*W.length+B)) B f)
    (big : 22*d < B) (gap : B < W.length+d) (wide : 2*W.length+B-(e+f) ≤ w) :
    U.length < s+(2*W.length+B-(e+f)) := by
  have early := cp.left _ on before
  unfold Span.stop at early
  exact h.three_bound ix tg fixed pre src stream eq on (by omega) first middle last lo hi left right front back big gap
    (fun t th => cp.at_pos t (by omega))

end Burnside253.Paths.Track
end

-- Burnside253/ClearArmRight
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! The right-hand clear arm, using the reflected bit solution of the
original full chart. No matching assumption at the other end is used. -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Square (Span Bar)
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k N j i s l r c w a d B e f : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p : ℕ → ℕ} {O Y : Config m} {A : Chain}
    {g : Cube T (withRoots T) one N p O}
    {F G U W X Z : Wd m}

theorem Hub.Stream53.rev_arm (st : Stream53 T one W) : Stream53 T one (invRev W) := by
  refine ⟨?_,?_⟩
  swap
  · intro Y A B e q mq lo hi
    have eq' : invRev Y = invRev B ++ ten W ++ invRev A := by
      simp only [e,FreeGroup.invRev_append,ten,S41.invRev_pow,List.append_assoc,FreeGroup.invRev_invRev]
    have len : Y.length = A.length+10*W.length+B.length := by
      rw [e,List.length_append,List.length_append,ten,length_flatten_replicate,FreeGroup.invRev_length]
    obtain ⟨v,mv,l1,l2,_⟩ := Marks.exists_mirror (nextRoots_ctx T (withRoots T) one rfl) (Marks.next_closed T one) mq
    rw [FreeGroup.invRev_length] at hi
    exact st.2 eq' v mv (by rw [FreeGroup.invRev_length];omega) (by rw [FreeGroup.invRev_length];omega)
  intro b root P pw pa
  have sel : Selection.Root T k b := root
  have rev := fracPower_invRev pw
  rw [FreeGroup.invRev_invRev] at rev
  have short := st.1 (sel.inverse le_rfl) rev (fracPower_invRev pa)
  rwa [FreeGroup.invRev_length,FreeGroup.invRev_length] at short

namespace Track

theorem ClearCopy.reverse_at {S : Finset ℕ} (cp : ClearCopy O Y S j c w s)
    (t : ℕ) (ht : t < w) :
    (invRev Y.w)[Y.w.length-(c+w)+t]? = (invRev O.w)[O.w.length-(s+w)+t]? := by
  have bound := cp.bound
  have old := cp.oldBound
  have e := cp.at_pos (w-1-t) (by omega)
  unfold invRev
  rw [List.getElem?_reverse (by rw [List.length_map];omega),
    List.getElem?_reverse (by rw [List.length_map];omega),List.getElem?_map,List.getElem?_map,
    List.length_map,List.length_map,
    show Y.w.length-1-(Y.w.length-(c+w)+t)=c+(w-1-t) by omega,
    show O.w.length-1-(O.w.length-(s+w)+t)=s+(w-1-t) by omega,e]

theorem Records.reverse_active (h : Records g A) (ix : Index (nextRoots T one) N p O)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (lb : 144 ≤ n) (on : i ∈ active N (Incoming.solve A n)) :
    ∃ (q : ℕ → ℕ) (H : Config m) (C : Chain) (f : Cube T (withRoots T) one N q H),
      Index (nextRoots T one) N q H ∧ Records f C ∧
      (∀ j, live C j → (entry C j).tie = f.priority listCode j) ∧
      Reflected N p q O H ∧ N+1-i ∈ active N (Incoming.solve C n) := by
  obtain ⟨q,H,C,f,base,iy,hf,tf⟩ := g.reversed_chart ix lb
  obtain ⟨hi,bit⟩ := mem_active.mp on
  have bits := h.reflect_solve hf (fun _ hj => g.reflected_at f base hj) tg tf
  exact ⟨q,H,C,f,iy,hf,tf,base,mem_active.mpr ⟨hi.reverse,(bits i hi).trans bit⟩⟩


theorem Records.clear_right [Burnside253.Paths.Hub.Stable T] (h : Records g A) (ix : Index (nextRoots T one) N p O)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (lb : 144 ≤ n) (fixed : X ∈ Decided.fixedWords T) (suf : U <:+ X) (src : U <:+ O.w)
    (on : i ∈ active N (Incoming.solve A n)) (late : O.w.length-(O.s i).stop ≤ l) :
    PairClear (nextRoots T one) (invRev O.w) l U.length
      (eitherMark (nextRoots T one) (invRev O.w) (invRev X)) := by
  obtain ⟨q,H,C,f',iy,hf,tf,base,on'⟩ := h.reverse_active ix tg lb on
  have cl := hf.clear_left (l:=l) iy tf (fixed_rev146 lb fixed) (prefix_invRev_of_suffix suf)
    (by rw [base.word];exact prefix_invRev_of_suffix src) on'
    (by rw [base.start (mem_active.mp on).1];exact late)
  rwa [base.word,FreeGroup.invRev_length] at cl


theorem Records.three_right [Burnside253.Paths.Hub.Stable T] (h : Records g A) (ix : Index (nextRoots T one) N p O)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (lb : 144 ≤ n) (fixed : X ∈ Decided.fixedWords T) (suf : U <:+ X) (src : U <:+ O.w)
    (stream : Stream53 T one W) (eq : Y.w = F++ten W++G)
    (cp : ClearCopy O Y (active N (Incoming.solve A n)) j c w s)
    (on : i ∈ active N (Incoming.solve A n)) (after : j < i)
    (first : Bar (nextRoots T one) Y.w d ⟨a,B⟩)
    (middle : Bar (nextRoots T one) Y.w d ⟨a+W.length,B⟩)
    (last : Bar (nextRoots T one) Y.w d ⟨a+2*W.length,B⟩)
    (lo : F.length < a) (hi : a+2*W.length+B < F.length+10*W.length)
    (left : e ≤ 21*d) (rightSize : f ≤ 21*d)
    (front : NoSpill (nextRoots T one) Y.w a B e)
    (back : NoSpill (nextRoots T one) (invRev Y.w) (Y.w.length-(a+2*W.length+B)) B f)
    (big : 22*d < B) (gap : B < W.length+d) (wide : 2*W.length+B-(e+f) ≤ w)
    (edge : c+w = a+2*W.length+B-f) :
    s+w < (O.w.length-U.length)+(2*W.length+B-(e+f)) := by
  obtain ⟨q,H,C,f',iy,hf,tf,base,on'⟩ := h.reverse_active ix tg lb on
  have old := cp.oldBound
  have right := cp.right _ on after
  have late : (H.s (N+1-i)).start ≤ O.w.length-(s+w) := by
    rw [base.start (mem_active.mp on).1]
    unfold Span.stop
    omega
  have eq' : invRev Y.w = invRev G ++ ten (invRev W) ++ invRev F := by
    simp only [eq,FreeGroup.invRev_append,ten,S41.invRev_pow,List.append_assoc]
  have len : Y.w.length = F.length+10*W.length+G.length := by
    rw [eq,List.length_append,List.length_append,ten,length_flatten_replicate]
  let a' := Y.w.length-(a+2*W.length+B)
  have mid : Bar (nextRoots T one) (invRev Y.w) d ⟨a'+(invRev W).length,B⟩ := by
    rw [FreeGroup.invRev_length,show a'+W.length=Y.w.length-(a+W.length+B) by unfold a';omega]
    exact middle.mirror (D:=withRoots T) rfl
  have en : Bar (nextRoots T one) (invRev Y.w) d ⟨a'+2*(invRev W).length,B⟩ := by
    rw [FreeGroup.invRev_length,show a'+2*W.length=Y.w.length-(a+B) by unfold a';omega]
    exact first.mirror (D:=withRoots T) rfl
  have st : Bar (nextRoots T one) (invRev Y.w) d ⟨a',B⟩ :=
    last.mirror (D:=withRoots T) rfl
  have same (t : ℕ) (ht : t < 2*(invRev W).length+B-(e+f)) :
      (invRev Y.w)[a'+f+t]? = H.w[O.w.length-(s+w)+t]? := by
    rw [FreeGroup.invRev_length] at ht
    rw [base.word,show a'+f=Y.w.length-(c+w) by unfold a';omega]
    exact cp.reverse_at t (by omega)
  have result := hf.three_bound iy tf (fixed_rev146 lb fixed) (prefix_invRev_of_suffix suf)
    (by rw [base.word];exact prefix_invRev_of_suffix src) stream.rev_arm eq' on' late st mid en
    (by rw [FreeGroup.invRev_length];unfold a';omega)
    (by rw [FreeGroup.invRev_length,FreeGroup.invRev_length];unfold a';omega)
    rightSize left back (by
      rw [FreeGroup.invRev_invRev,FreeGroup.invRev_length,FreeGroup.invRev_length,
        show Y.w.length-(a'+2*W.length+B)=a by unfold a';omega]
      exact front)
    big (by rwa [FreeGroup.invRev_length]) (fun t ht => same t (by omega))
  rw [FreeGroup.invRev_length,FreeGroup.invRev_length] at result
  omega

end Track
end Burnside253.Paths
end

-- Burnside253/ClearLimits
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! A cut containing six translates, or two exterior cuts one
of which contains three, are the only possibilities. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Descending (State)
open Burnside253.Step (withRoots)
open Square (Span Bar)
variable {m n k N i j h a b c d q r B s u t : ℕ}
    {T : TowerFull m n 10 0 (k : ℕ∞)} {one : 1 ≤ n} {D : RankData m}
    {p : ℕ → ℕ} {O Y : Config m} {x : State} {F G W U M V X Z : Wd m}
    {g : Cube T D one N p O}


/-- A block of z+1 consecutive copies, all between two active positions. -/
structure AtCut (T : TowerFull m n 10 0 (k : ℕ∞)) (one : 1 ≤ n)
    (Y : Config m) (S : Finset ℕ) (q s j a d B z : ℕ) : Prop where
  pos : 0 < d
  wide : 22*d < B
  extra : z < 7 → 30*d < B
  step : B < s+d
  lo : q < a
  hi : a+z*s+B < q+10*s
  gap : Corridor Y S j a (a+z*s)
  clean : (∀ t, t ≤ z → Marked (nextRoots T one) Y.w d ⟨a+t*s,B⟩ 30) ∨
    ((∀ i ∈ S, i ≤ j → (Y.s i).stop ≤ a+d) ∧
     (∀ i ∈ S, j < i → a+z*s+B ≤ (Y.s i).start+d))
  bars : ∀ t, t ≤ z → Bar (nextRoots T one) Y.w d ⟨a+t*s,B⟩

structure CutLimits (T : TowerFull m n 10 0 (k : ℕ∞)) (one : 1 ≤ n)
    (O Y : Config m) (S : Finset ℕ) (U M : Wd m) (q s : ℕ) : Prop where
  six_left : ∀ {j a d B i}, AtCut T one Y S q s j a d B 5 →
    i ∈ S → j < i → (O.s i).start ≤ U.length+M.length → False
  six_right : ∀ {j a d B i}, AtCut T one Y S q s j a d B 5 →
    i ∈ S → i ≤ j → U.length ≤ (O.s i).stop → False
  three_left : ∀ {j a d B i}, AtCut T one Y S q s j a d B 2 →
    i ∈ S → j < i → (O.s i).start ≤ U.length → False
  three_right : ∀ {j a d B i}, AtCut T one Y S q s j a d B 2 →
    i ∈ S → i ≤ j → U.length+M.length ≤ (O.s i).stop → False

theorem EightRuns.portion {S : Finset ℕ} (run : EightRuns T one Y q s a d B)
    (big : 30*d < B) (mk : ∀ t, t < 8 → Marked (nextRoots T one) Y.w d ⟨a+t*s,B⟩ 30) (start len : ℕ) (fit : start+len < 8)
    (gap : Corridor Y S j (a+start*s) (a+(start+len)*s)) :
    AtCut T one Y S q s j (a+start*s) d B len := by
  have hi := (run.copies _ fit).2.1
  rw [Nat.add_mul,←Nat.add_assoc] at hi gap
  have all (t : ℕ) (ht : t ≤ len) : Marked (nextRoots T one) Y.w d ⟨a+start*s+t*s,B⟩ 30 := by
    have h := mk (start+t) (by omega)
    rw [Nat.add_mul,←Nat.add_assoc] at h
    exact h
  suffices bars : ∀ t, t ≤ len → Bar (nextRoots T one) Y.w d ⟨a+start*s+t*s,B⟩ by
    exact ⟨run.pos,by omega,fun _ => by omega,run.step,(run.copies start (by omega)).1,hi,gap,
       .inl all,bars⟩
  intro t le
  have bar := (run.copies (start+t) (by omega)).2.2
  rw [Nat.add_mul,←Nat.add_assoc] at bar
  exact bar

structure OuterPair (Y : Config m) (N : ℕ) (x : State) (i j a b : ℕ) : Prop where
  left : i ∈ active N x
  right : j ∈ active N x
  le : i ≤ j
  before : ∀ k ∈ active N x, k < i → (Y.s k).start < a
  after : ∀ k ∈ active N x, j < k → b < (Y.s k).start
  empty : ∀ k ∈ active N x, i < k → k < j → False

theorem EightRuns.outer (run : EightRuns T one Y q s a d B)
    (ord : Ordered (nextRoots T one) N p Y)
    (count : (innerTurns N Y x q s).card ≤ 2)
    (ne : (innerTurns N Y x q s).Nonempty) :
    ∃ i j, OuterPair Y N x i j a (a+7*s) ∧
      i ∈ innerTurns N Y x q s ∧ j ∈ innerTurns N Y x q s := by
  let S := innerTurns N Y x q s
  let i := S.min' ne
  let j := S.max' ne
  have li : i ∈ S := S.min'_mem ne
  have lj : j ∈ S := S.max'_mem ne
  obtain ⟨first,bi⟩ := mem_innerTurns.mp li
  obtain ⟨last,bj⟩ := mem_innerTurns.mp lj
  refine ⟨i,j,⟨mem_active.mpr ⟨first.1,bi⟩,mem_active.mpr ⟨last.1,bj⟩,
    S.min'_le _ lj,?_,?_,?_⟩,li,lj⟩
  · intro k act lt
    simpa using run.preceding ord first act lt (fun e => lt.not_ge (S.min'_le _ e))
  · intro k act lt
    exact run.beyond ord last act lt (fun e => lt.not_ge (S.le_max' _ e))
  intro k act lt gt
  obtain ⟨on,bit⟩ := mem_active.mp act
  have st := first.2.1.trans (ord.lt _ _ first.1 on lt)
  have en := ((ord.bar _ on).order (ord.bar _ last.1) (ord.lt _ _ on last.1 gt)).trans last.2.2
  have lk : k ∈ S := mem_innerTurns.mpr ⟨⟨on,st,en⟩,bit⟩

  have sub : ({i,k,j} : Finset ℕ) ⊆ S := by
    simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff] using And.intro li (And.intro lk lj)
  have mx := (Finset.card_le_card sub).trans count
  rw [Finset.card_insert_of_notMem (by simp [lt.ne,(lt.trans gt).ne]),
    Finset.card_insert_of_notMem (by simp [gt.ne]),Finset.card_singleton] at mx
  omega

end Burnside253.Paths.Track
end

-- Burnside253/ClearArmRun
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! A 32-period reading on the infinite stream creates eight full
maximal runs in the window. In the absence of strict active images
all eight starts lie at a single cut of the active list. -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind BurnsideOdd.S72 BurnsideOdd.S72c
open LocalGeometry Geometry Windows Hub Track
open Descending (Chain entry live State)
open Burnside253.Step (withRoots)
open Square (Span Bar)
variable {m n k N i j s q d B a : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p : ℕ → ℕ} {O Y : Config m} {x : State} {A : Chain}
    {g : Cube T (withRoots T) one N p O}
    {F G U V W X Z M b P : Wd m}

theorem Track.stream_short_of {D : Roots (Fin m × Bool)} {y : Line (Fin m × Bool)} {a b : ℕ} {cost : ℕ → ℕ}
    (stream : ∀ {v : Wd m}, v ∈ D.set → ∀ {P : Wd m},
      FracPower W P → FracPower v P → P.length < cost v.length)
    (eq : X = F++ten W++G) (cy : D.family.current y) (rd : Reads X y a b)
    (lo : F.length ≤ a) (hi : b ≤ F.length+10*W.length) :
    b < a+cost y.p := by
  obtain ⟨v,root,u,rfl⟩ := cy
  have vp := (D.primitive _ root).length_pos
  change b < a+cost v.length
  let P := Transport.part X a b
  have size : P.length = b-a := Transport.size rd.bound
  have pv : FracPower v P := by
    apply fracPower_of_letters vp (ρ:=u+a)
    intro j hj
    rw [size] at hj
    unfold P
    rw [Transport.part,List.getElem?_take_of_lt hj,List.getElem?_drop,
      rd.at_pos _ (by omega) (by omega),lineOf_pw,Nat.add_assoc]
  have pw : FracPower W P := by
    by_cases pos : 0 < W.length
    · apply fracPower_of_letters pos (ρ:=a-F.length)
      intro j hj
      rw [size] at hj
      unfold P
      rw [Transport.part,List.getElem?_take_of_lt hj,List.getElem?_drop,eq,
        show a+j = F.length+(a-F.length+j) by omega,
        at_middle F _ G (by rw [ten,length_flatten_replicate];omega),ten,
        Sec72.getElem?_pow (by omega)]
    have empty : P = [] := List.length_eq_zero_iff.mp (by omega)
    rw [empty]
    exact ⟨0,List.infix_refl _⟩
  have := stream root pw pv
  omega

theorem Track.stream_short {D : Roots (Fin m × Bool)} {y : Line (Fin m × Bool)} {a b c : ℕ}
    (stream : ∀ {v : Wd m}, v ∈ D.set → ∀ {P : Wd m},
      FracPower W P → FracPower v P → P.length < c*v.length)
    (eq : X = F++ten W++G) (cy : D.family.current y) (rd : Reads X y a b)
    (lo : F.length ≤ a) (hi : b ≤ F.length+10*W.length) :
    b < a+c*y.p :=
  stream_short_of (cost:=fun p => c*p) stream eq cy rd lo hi

def Hub.Stream32 (T : TowerFull m n 10 0 (k : ℕ∞)) (one : 1 ≤ n) (W : Wd m) : Prop :=
  ∀ {b : Wd m}, b ∈ (nextRoots T one).set → ∀ {P : Wd m},
    FracPower W P → FracPower b P → 22*b.length < P.length →
      ¬Marked (nextRoots T one) P b.length ⟨0,P.length⟩ 22

theorem Track.complete_run {y : Line (Fin m × Bool)} (h : Reads P y 0 P.length) :
    Run P y 0 P.length :=
  ⟨h,fun i hi => by omega,by simp⟩

theorem Hub.Stream32.width (st : Stream32 T one W)
    (root : b ∈ (nextRoots T one).set) (hw : FracPower W P) (hb : FracPower b P) :
    P.length ≤ 31*b.length := by
  by_contra! long
  obtain ⟨u,read⟩ := (frac_iff root.prim [] P []).mp hb
  simp only [List.nil_append,List.append_nil,List.length_nil,zero_add] at read
  apply st root hw hb (by omega)
  apply Marked.of_long _ (by dsimp;omega)
  exact Bar.of_long (by dsimp;omega) ⟨b,root,u,rfl⟩ rfl (by simpa only [Span.stop,zero_add] using complete_run read)

theorem Hub.Stream32.to53 (st : Stream32 T one W) : Stream53 T one W := by
  refine ⟨?_,?_⟩
  swap
  · intro Y A B eq q mq lo hi
    have good := Marks.mem_iff.mp mq
    have bd := stream_short_of (cost:=fun p => 31*p+1)
      (by intro v h P pw pv; exact Nat.lt_succ_of_le (st.width h pw pv)) eq good.current good.run.toReads lo.le hi.le
    have := good.long
    have := q.line.pos
    omega
  intro b root P hw hb
  have := st.width root hw hb
  have := root.prim.length_pos
  omega

namespace Track

theorem Ordered.window_split {D : Roots (Fin m × Bool)}
    (ord : Ordered D N p Y) (none : innerTurns N Y x q s = ∅) :
    ∃ j, j ≤ N ∧ (∀ i, On N i → i ≤ j → (Y.s i).start ≤ q) ∧
      ∀ i ∈ active N x, j < i → q+10*s ≤ (Y.s i).stop := by
  classical
  let good i := On N i ∧ (Y.s i).start ≤ q
  let j := Nat.findGreatest good N
  refine ⟨j,Nat.findGreatest_le _,?_,?_⟩
  · intro i hi le
    have last : good j := Nat.findGreatest_of_ne_zero (P:=good) (n:=N) rfl
      (hi.1.trans_le le).ne'
    rcases le.eq_or_lt with rfl|lt
    · exact last.2
    exact (ord.lt _ _ hi last.1 lt).le.trans last.2
  intro i mem lt
  obtain ⟨on,bit⟩ := mem_active.mp mem
  have left : q < (Y.s i).start := by
    by_contra! bad
    exact Nat.findGreatest_is_greatest (P:=good) lt on.2 ⟨on,bad⟩
  by_contra! bad
  have inner : i ∈ innerTurns N Y x q s := mem_innerTurns.mpr ⟨⟨on,left,bad⟩,bit⟩
  rw [none] at inner
  exact Finset.notMem_empty i inner

/-- Leave a visible part of the preceding and following translates.
An active site coming from the boundary must stop at that preceding
copy, even if only its last eleven periods are present. -/
def Buffered (Y : Config m) (q v a d B : ℕ) : Prop :=
  ∃ V : Line (Fin m × Bool), V.p=v ∧ Reads Y.w V q (q+10*v) ∧
    q+v+11*d ≤ a+B ∧ a+8*v+11*d ≤ q+10*v

private theorem guard_left {I : Span} {p v : ℕ} {V : Line (Fin m × Bool)}
    (block : Reads Y.w V q (q+10*v)) (per : V.p=v)
    (fst : Bar (nextRoots T one) Y.w d ⟨a,B⟩)
    (before : Bar (nextRoots T one) Y.w p I)
    (lo : q+v+11*d ≤ a+B) (hi : a+B < q+10*v) (wide : 22*d < B)
    (gap : B < v+d) (start : I.start ≤ q) :
    I.stop ≤ a+d := by
  by_contra! long
  obtain ⟨_,z,cz,pz,rz⟩ := fst
  obtain ⟨_,y,cy,_,ry⟩ := before
  change Run _ z a (a+B) at rz
  obtain ⟨u,cu,_,align⟩ := (nextRoots T one).translate cy 0 v
  have shared (i : ℕ) (le : a+B-11*d ≤ i) (lt : i ≤ a+B) :
      Y.w[i]? = some (u.letter i) := by
    have e := align (i-v)
    rw [Nat.add_sub_of_le (by omega),zero_add] at e
    rw [e,←ry.at_pos _ (by omega) (by omega),block.at_pos i (by omega) (by omega),
      block.at_pos (i-v) (by omega) (by omega)]
    have line := V.periodic (i-v)
    rw [per,Nat.sub_add_cancel (by omega)] at line
    rw [line]
  have agree : Match z u (a+B-11*d) (11*d) := by
    intro i le lt
    apply Option.some.inj
    rw [←rz.at_pos _ (by omega) (by omega)]
    exact shared _ le (by omega)
  have id : z=u := by
    by_contra ne
    have := (overlap cz cu ne agree).1
    omega
  exact rz.right (by rw [id];exact shared _ (by omega) le_rfl)

private theorem guard_right {I : Span} {p v : ℕ} {V : Line (Fin m × Bool)}
    (block : Reads Y.w V q (q+10*v)) (per : V.p=v)
    (last : Bar (nextRoots T one) Y.w d ⟨a,B⟩)
    (after : Bar (nextRoots T one) Y.w p I)
    (hi : a+v+11*d ≤ q+10*v) (lo : q < a) (wide : 22*d < B)
    (gap : B < v+d) (stop : q+10*v ≤ I.stop) :
    a+B ≤ I.start+d := by
  by_contra! long
  obtain ⟨_,z,cz,pz,rz⟩ := last
  obtain ⟨_,y,cy,_,ry⟩ := after
  change Run _ z a (a+B) at rz
  obtain ⟨u,cu,_,align⟩ := (nextRoots T one).translate cy v 0
  have shared (i : ℕ) (le : a-1 ≤ i) (lt : i < a+11*d) :
      Y.w[i]? = some (u.letter i) := by
    have e := align i
    rw [zero_add,Nat.add_comm v] at e
    rw [e,←ry.at_pos _ (by omega) (by omega),block.at_pos i (by omega) (by omega),
      block.at_pos (i+v) (by omega) (by omega)]
    have line := V.periodic i
    rw [per] at line
    rw [line]
  have agree : Match z u a (11*d) := by
    intro i le lt
    apply Option.some.inj
    rw [←rz.at_pos _ (by omega) (by omega)]
    exact shared _ (by omega) lt
  have id : z=u := by
    by_contra ne
    have := (overlap cz cu ne agree).1
    omega
  exact rz.left (a-1) (by omega) (by rw [id];exact shared _ le_rfl (by omega))

theorem EightRuns.empty_cut (run : EightRuns T one Y q s a d B)
    (ord : Ordered (nextRoots T one) N p Y) (big : 22*d < B)
    (clean : Buffered Y q s a d B)
    (none : innerTurns N Y x q s = ∅) :
    ∃ j, AtCut T one Y (active N x) q s j a d B 7 := by
  obtain ⟨j,_,left,right⟩ := ord.window_split none
  have lo : q < a := by simpa using (run.copies 0 (by decide)).1
  have fst : Bar (nextRoots T one) Y.w d ⟨a,B⟩ := by
    simpa using (run.copies 0 (by decide)).2.2
  obtain ⟨last,hi,bar⟩ := run.copies 7 (by decide)
  obtain ⟨V,per,block,l,r⟩ := clean
  refine ⟨j,run.pos,big,by omega,run.step,lo,hi,⟨?_,?_⟩,.inr ⟨?_,?_⟩,fun t ht => (run.copies t (by omega)).2.2⟩
  · intro i active le
    exact (left i (mem_active.mp active).1 le).trans_lt lo
  · intro i active lt
    have last := right _ active lt
    have hit := ord.bar _ (mem_active.mp active).1
    by_contra! bad
    rcases bad.eq_or_lt with e|e
    · rw [(hit.inject bar e).1] at last
      exact hi.not_ge last
    exact hi.not_ge (last.trans (hit.order bar e).le)
  · intro i active le
    have on := (mem_active.mp active).1
    exact guard_left block per fst (ord.bar _ on) l (by omega) big run.step (left i on le)
  intro i active lt
  exact guard_right block per bar (ord.bar _ (mem_active.mp active).1) (by omega) last big
    run.step (right _ active lt)

private theorem marked_at_part {H K : Wd m} {y : Line (Fin m × Bool)}
    (h : Marked (nextRoots T one) P y.p ⟨0,P.length⟩ 22)
    (cut : Y.w = H++P++K) (read : Reads Y.w y H.length (H.length+P.length)) :
    ∃ a, H.length ≤ a ∧ a+22*y.p ≤ H.length+P.length ∧ y.clean a := by
  obtain ⟨x,cx,px,rx,a,l,r,cl⟩ := h
  obtain ⟨v,cv,pv,align⟩ := (nextRoots T one).translate cx 0 H.length
  change a+22*y.p ≤ 0+P.length at r
  have rel : v=y := by
    apply eq_of_one (s:=H.length) (n:=P.length) _ (pv.trans px) (by omega)
    intro i lo hi
    let j := i-H.length
    have e : H.length+j=i := Nat.add_sub_of_le lo
    have match₁ := align j
    rw [e,Nat.zero_add] at match₁
    rw [match₁]
    apply Option.some.inj
    have lt : j < P.length := by unfold j;omega
    rw [←read.at_pos i lo hi,cut,←e,at_middle H _ K lt]
    exact (rx.at_pos j (Nat.zero_le _) (by change j < 0+P.length;omega)).symm
  subst v
  refine ⟨H.length+a,by omega,by omega,?_⟩
  apply (Line.clean_transfer px.symm (fun j => ?_)).mpr cl
  simpa only [Nat.add_assoc,zero_add] using align (a+j)

set_option maxHeartbeats 800000 in
private theorem eight_marked {V y : Line (Fin m × Bool)}
    (block : Reads Y.w V q (q+10*V.p)) (cy : (nextRoots T one).family.current y)
    (run : Run Y.w y s (s+B)) (hl : q < s) (hr : s+B < q+10*V.p)
    (step : B < V.p+y.p)
    (cl : ∃ t, s ≤ t ∧ t+22*y.p ≤ s+B ∧ y.clean t) :
    ∃ a, EightRuns T one Y q V.p a y.p B ∧
      Buffered Y q V.p a y.p B := by
  obtain ⟨t,l,r,clean⟩ := cl
  let a₀ := q+1+(s-q-1)%V.p
  let k₀ := (s-q-1)/V.p
  have left₀ : q < a₀ := by unfold a₀; omega
  have right₀ : a₀ ≤ q+V.p := by
    have := Nat.mod_lt (s-q-1) V.pos
    unfold a₀; omega
  have rep : s = a₀+k₀*V.p := by
    have := Nat.mod_add_div' (s-q-1) V.p
    unfold a₀ k₀; omega
  have pos := y.pos
  obtain ⟨a,left,right,bf,trans⟩ : ∃ a, q < a ∧ a+8*V.p+11*y.p ≤ q+10*V.p ∧
      q+V.p+11*y.p ≤ a+B ∧ ∀ i, V.letter (a-1+i) = V.letter (a₀-1+i) := by
    by_cases ok : q+V.p+11*y.p ≤ a₀+B
    · exact ⟨a₀,left₀,by omega,ok,fun _ => rfl⟩
    exact ⟨a₀+V.p,by omega,by omega,by omega,fun i => by
      rw [show a₀+V.p-1+i=a₀-1+i+V.p by omega,V.periodic]⟩
  have inside (j : ℕ) (le : j ≤ 7) : q < a+j*V.p ∧ a+j*V.p+B < q+10*V.p := by
    have := Nat.mul_le_mul_right V.p le
    omega
  suffices all : ∀ j, j ≤ 7 → Marked (nextRoots T one) Y.w y.p ⟨a+j*V.p,B⟩ 22 by
    refine ⟨a,⟨pos,by omega,step,?_⟩,⟨V,rfl,block,bf,right⟩⟩
    intro j hj
    obtain ⟨z,cz,pz,rz,_⟩ := all j (by omega)
    exact ⟨(inside j (by omega)).1,(inside j (by omega)).2,
      Bar.of_long (by dsimp;omega) cz pz rz⟩
  intro j hj
  obtain ⟨lo,hi⟩ := inside j hj
  obtain ⟨z,cz,pz,ez⟩ := (nextRoots T one).translate cy (s-1) (a+j*V.p-1)
  have copy (i : ℕ) (fit : i ≤ B+1) : Y.w[a+j*V.p-1+i]? = Y.w[s-1+i]? := by
    rw [block.at_pos _ (by omega) (by omega), block.at_pos _ (by omega) (by omega)]
    rw [show a+j*V.p-1+i = a-1+i+j*V.p by omega,
        show s-1+i = a₀-1+i+k₀*V.p by omega,
        periodic_add_mul V.periodic, periodic_add_mul V.periodic,trans]
  refine ⟨z,cz,pz,?_,a+j*V.p+(t-s),by dsimp;omega,by dsimp [Span.stop];omega,?_⟩
  · change Run Y.w z (a+j*V.p) (a+j*V.p+B)
    refine ⟨⟨by omega,by have := block.bound;omega,?_⟩,?_,?_⟩
    · intro i le lt
      let u := i-(a+j*V.p-1)
      have hu : a+j*V.p-1+u = i := by unfold u; omega
      have cp := copy u (by omega)
      rw [hu] at cp
      rw [cp,run.at_pos _ (by omega) (by omega),←hu,ez]
    · intro i h
      have cp := copy 0 (by omega)
      have letter := ez 0
      simp only [add_zero] at cp letter
      rw [show i=a+j*V.p-1 by omega,cp,letter]
      exact run.left _ (by omega)
    · have cp := copy (B+1) le_rfl
      have letter := ez (B+1)
      rw [show a+j*V.p-1+(B+1) = a+j*V.p+B by omega,
        show s-1+(B+1) = s+B by omega] at cp letter
      rw [cp,letter]
      exact run.right
  · apply (Line.clean_transfer pz (fun i => ?_)).mpr clean
    have lin := ez (t-s+1+i)
    rw [show s-1+(t-s+1+i)=t+i by omega,
      show a+j*V.p-1+(t-s+1+i)=a+j*V.p+(t-s)+i by omega] at lin
    exact lin


/-- The threshold 11 is enough to place eight runs.  The maximal
extension may be longer than the sample. -/
theorem EightRuns.of_cube (hw : Primitive W) (eq : Y.w = F++ten W++G)
    (root : b ∈ (nextRoots T one).set) (frac : FracPower b P)
    (occ : P <:+: (List.replicate 3 W).flatten) (large : 11*b.length ≤ P.length)
    (mark : Marked (nextRoots T one) P b.length ⟨0,P.length⟩ 22) :
    ∃ a B, P.length ≤ B ∧ EightRuns T one Y F.length W.length a b.length B ∧
      Buffered Y F.length W.length a b.length B := by
  have len := occ.length_le
  rw [length_flatten_replicate] at len
  have pos := ((nextRoots T one).primitive _ root).length_pos
  have small : b.length < W.length := by omega
  obtain ⟨L,R,sub⟩ := occ
  let H := F ++ (List.replicate 1 W).flatten ++ L
  let K := R ++ (List.replicate 6 W).flatten ++ G
  have cut : Y.w = H ++ P ++ K := by
    have split : ten W = (List.replicate 1 W).flatten ++ (List.replicate 3 W).flatten ++
        (List.replicate 6 W).flatten := by
      rw [←flatten_replicate_add,←flatten_replicate_add];rfl
    rw [eq,split,←sub]
    simp only [H,K,List.append_assoc]
  have mlen := congrArg List.length sub
  simp only [List.length_append,length_flatten_replicate] at mlen
  have lower : F.length+W.length ≤ H.length := by simp [H]
  have upper : H.length+P.length+W.length ≤ F.length+10*W.length := by
    simp only [H,List.length_append,length_flatten_replicate,one_mul];omega
  obtain ⟨V,vp,block⟩ := ten_reads hw F G
  unfold ten at eq
  rw [←eq] at block
  obtain ⟨t,rd⟩ := (frac_iff ((nextRoots T one).primitive _ root) H P K).mp frac
  rw [←cut] at rd
  let y := lineOf b ((nextRoots T one).primitive _ root) t
  have py : y.p=b.length := rfl
  have cur : (nextRoots T one).family.current y := ⟨b,root,t,rfl⟩
  have diff : V ≠ y := fun e => small.ne (py.symm.trans ((congrArg Line.p e.symm).trans vp))
  obtain ⟨l,r,lo,hi,run⟩ := Windows.maximal (show Reads Y.w y _ _ from rd)
  have left : F.length < l := by
    by_contra! bad
    have both := block.common run.toReads (l:=F.length) (r:=H.length+P.length)
      le_rfl bad (by omega) hi
    exact diff (eq_of_sum both (by omega))
  have right : r < F.length+10*W.length := by
    by_contra! bad
    have both := block.common run.toReads (l:=H.length) (r:=F.length+10*W.length)
      (by omega) lo le_rfl bad
    exact diff (eq_of_sum both (by omega))
  have extended : Run Y.w y l (l+(r-l)) := by rw [Nat.add_sub_of_le run.order];exact run
  rw [←vp] at block
  have endp : l+(r-l)<F.length+10*V.p := by omega
  have fit := run_fit block extended left endp
  obtain ⟨c,lc,rc,cl⟩ := marked_at_part (T:=T) (one:=one) (y:=y) mark cut rd
  obtain ⟨a,run',all⟩ := eight_marked block cur extended left endp fit.1
    ⟨c,by omega,by omega,cl⟩
  rw [vp,py] at run' all
  exact ⟨a,r-l,by omega,run',all⟩

theorem EightRuns.of_stream (hw : NewFree T W) (old : Y.w ∈ T.Can k)
    (eq : Y.w = F++ten W++G) (root : b ∈ (nextRoots T one).set)
    (pw : FracPower W P) (frac : FracPower b P) (large : 11*b.length ≤ P.length)
    (mark : Marked (nextRoots T one) P b.length ⟨0,P.length⟩ 22) :
    ∃ a B, P.length ≤ B ∧ EightRuns T one Y F.length W.length a b.length B ∧
      Buffered Y F.length W.length a b.length B := by
  have short := (hw.stream_bounds one old ⟨F,G,eq.symm⟩ root pw frac).2
  obtain ⟨j,d,pre⟩ := S44b.frac_prefix_rot hw.1.length_pos pw
  have two : P <+: (List.replicate 2 (W.rotate j)).flatten :=
    S44b.prefix_pow_comparable pre (List.prefix_refl _)
      (by rw [length_flatten_replicate,List.length_rotate];omega)
  exact of_cube hw.1 eq root frac (two.isInfix.trans (rotation_infix W j 2)) large mark

end Track
end Burnside253.Paths
end

-- Burnside253/ClearCases
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Which cuts can hold all the transferred readings? -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Descending (State)
open Burnside253.Step (withRoots)
open Square (Span Bar)
variable {m n k N i j h a b c d q r B s u t : ℕ}
    {T : TowerFull m n 10 0 (k : ℕ∞)} {one : 1 ≤ n} {D : RankData m}
    {p : ℕ → ℕ} {O Y : Config m} {x : State} {F G W U M V X Z : Wd m}
    {g : Cube T D one N p O}

namespace OuterPair
variable (e : OuterPair Y N x i j a b) (ord : Ordered (nextRoots T one) N p Y)
include e ord

theorem front (endp : c < (Y.s i).start) : Corridor Y (active N x) (i-1) a c := by
  have src := (mem_active.mp e.left).1
  have pos := src.1
  refine ⟨fun k act le => e.before _ act (by omega),?_⟩
  intro k act gt
  rcases (show i ≤ k by omega).eq_or_lt with rfl|lt
  · exact endp
  exact endp.trans (ord.lt _ _ src (mem_active.mp act).1 lt)

theorem back (st : (Y.s j).start < c) : Corridor Y (active N x) j c b := by
  refine ⟨?_,fun k act lt => e.after _ act lt⟩
  intro k act le
  rcases le.eq_or_lt with rfl|lt
  · exact st
  exact (ord.lt _ _ (mem_active.mp act).1 (mem_active.mp e.right).1 lt).trans st

theorem middle (lo : (Y.s i).start < c) (hi : r < (Y.s j).start) :
    Corridor Y (active N x) i c r := by
  constructor
  · intro k act le
    rcases le.eq_or_lt with rfl|lt
    · exact lo
    exact (ord.lt _ _ (mem_active.mp act).1 (mem_active.mp e.left).1 lt).trans lo
  intro k act gt
  rcases (show j ≤ k from le_of_not_gt (e.empty k act gt)).eq_or_lt with rfl|lt
  · exact hi
  exact hi.trans (ord.lt _ _ (mem_active.mp e.right).1 (mem_active.mp act).1 lt)

omit ord in
theorem swap (lt : i < j) (hit : Corridor Y (active N x) i c r) :
    Corridor Y (active N x) (j-1) c r := by
  apply hit.move
  intro k act
  by_cases low : k ≤ i
  · omega
  have := le_of_not_gt (e.empty k act (by omega))
  omega

end OuterPair

theorem EightRuns.gap_cases (run : EightRuns T one (g.v x) q s a d B)
    (big : 30*d < B) (mk : ∀ t, t < 8 → Marked (nextRoots T one) (g.v x).w d ⟨a+t*s,B⟩ 30)
    (e : OuterPair (g.v x) N x i j a (a+7*s))
    (l : i ∈ g.shortActive x) (r : j ∈ g.shortActive x) :
    (OpenBefore g x i ∧ AtCut T one (g.v x) (active N x) q s (i-1) (a+0*s) d B 5) ∨
    (OpenAfter g x j ∧ AtCut T one (g.v x) (active N x) q s j (a+2*s) d B 5) ∨
    (OpenAfter g x i ∧ AtCut T one (g.v x) (active N x) q s i (a+1*s) d B 5) ∨
    (i < j ∧ OpenBefore g x i ∧ OpenAfter g x j ∧
      (AtCut T one (g.v x) (active N x) q s (i-1) (a+0*s) d B 2 ∨
       AtCut T one (g.v x) (active N x) q s j (a+5*s) d B 2)) := by
  let Y := g.v x
  have pos := run.space
  have ord := (g.valid x).toOrdered
  have li := (mem_active.mp e.left).1
  have rj := (mem_active.mp e.right).1
  have first (st : a < (Y.s i).start) : OpenBefore g x i := by
    have bar := (run.copies 0 (by decide)).2.2
    simp only [Nat.zero_mul,Nat.add_zero] at bar
    exact g.protected_left (e.front ord st) bar (by simpa using mk 0 (by decide)) e.left
  have last (en : (Y.s j).start < a+7*s) : OpenAfter g x j :=
    g.protected_right (e.back ord en) (run.copies 7 (by decide)).2.2 (mk 7 (by decide)) e.right

  have central (t : ℕ) (bt : t < 8) (lo : (Y.s i).start < a+t*s) (hi : a+t*s < (Y.s j).start) :
      OpenAfter g x i ∧ OpenBefore g x j := by
    have lt : i < j := e.le.lt_of_ne (by rintro rfl;omega)
    have p := e.middle ord lo hi
    exact ⟨g.protected_right p (run.copies t bt).2.2 (mk t bt) e.left,
      g.protected_left (e.swap lt p) (run.copies t bt).2.2 (mk t bt) e.right⟩
  by_cases far : a+5*s < (Y.s i).start
  · left
    refine ⟨first (by omega),run.portion big mk 0 5 (by decide) ?_⟩
    rw [Nat.zero_mul,Nat.add_zero]
    exact e.front ord far
  right
  by_cases endp : (Y.s j).start < a+2*s
  · exact .inl ⟨last (by omega),run.portion big mk 2 5 (by decide) (e.back ord endp)⟩
  right
  by_cases st : a < (Y.s i).start
  · have lft := first st
    have en : (Y.s j).start < a+7*s := by
      by_contra! no
      exact not_both l lft (central 6 (by decide) (by omega) (by omega)).1
    have rgt := last en
    have lt : i < j := e.le.lt_of_ne (by rintro rfl;exact not_both l lft rgt)
    refine .inr ⟨lt,lft,rgt,?_⟩
    by_cases m : a+2*s < (Y.s i).start
    · left
      apply run.portion big mk 0 2 (by decide)
      rw [Nat.zero_mul,Nat.add_zero]
      exact e.front ord m
    have last3 : (Y.s j).start < a+5*s := by
      by_contra! no
      exact not_both l lft (central 3 (by decide) (by omega) (by omega)).1
    exact .inr (run.portion big mk 5 2 (by decide) (e.back ord last3))

  obtain ⟨lo,hi⟩ := central 1 (by decide) (by omega) (by omega)
  have en : a+7*s ≤ (Y.s j).start := le_of_not_gt (fun z => not_both r hi (last z))
  have ctr := e.middle ord (show (Y.s i).start < a+1*s by omega)
    (show a+6*s < (Y.s j).start by omega)
  exact .inl ⟨lo,run.portion big mk 1 5 (by decide) ctr⟩

end Burnside253.Paths.Track
end

-- Burnside253/ClearKeepSix
section
-- SPDX-License-Identifier: GPL-3.0-only




/-! Six successive translations in an active gap. Once the arm ends
before the first three have been traversed, two complete translations
would each spend more than 31 periods on the seam. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open FreeGroup (invRev)
open Square (Bar Span)
open Descending (State)
variable {m n k N i j a b c d s w t u B : ℕ}
    {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m} {hn : 1 ≤ n}
    {O Z : Config m} {S : Finset ℕ} {p : ℕ → ℕ}
open WindowTurn
structure Trims (T : TowerFull m n 10 0 (k : ℕ∞)) (hn : 1 ≤ n)
    (Y : Config m) (a b B d e f : ℕ) : Prop where
  lo : 11*d ≤ e ∧ e ≤ 21*d
  hi : 11*d ≤ f ∧ f ≤ 21*d
  front : NoSpill (nextRoots T hn) Y.w a B e
  back : NoSpill (nextRoots T hn) (invRev Y.w) (Y.w.length-(b+B)) B f

namespace AtCut
variable {Y : Config m} {U M V : Wd m} {v z q e f : ℕ}
    {g : Cube T D hn N p O} {x : State}

theorem keep (h : AtCut T hn (g.v x) (active N x) q v j a d B z) (hz : 2 ≤ z) :
    ∃ e f s, Trims T hn (g.v x) a (a+z*v) B d e f ∧
      ClearCopy O (g.v x) (active N x) j (a+e) (z*v+B-(e+f)) s := by
  let Y := g.v x
  let S := active N x
  have fst : Bar (nextRoots T hn) Y.w d ⟨a,B⟩ := by
    simpa only [zero_mul,add_zero] using h.bars 0 (Nat.zero_le z)
  have last := h.bars z le_rfl
  have bound : a+z*v+B ≤ Y.w.length := last.bound
  have space := Nat.mul_le_mul_right v hz
  have big := h.wide
  have pd := h.pos
  have gap := h.step
  have rev : Bar (nextRoots T hn) (invRev Y.w) d ⟨Y.w.length-(a+z*v+B),B⟩ :=
    last.mirror g.rules.selected
  obtain ⟨e,el,eh,front,before⟩ : ∃ e, 11*d ≤ e ∧ e ≤ 21*d ∧
      NoSpill (nextRoots T hn) Y.w a B e ∧
      ∀ i ∈ S.filter (· ≤ j), (Y.s i).stop+10*d ≤ a+e := by
    rcases h.clean with full|ends
    · have clean := full 0 (by omega)
      rw [zero_mul,add_zero] at clean
      obtain ⟨e,el,eh,no,bf⟩ := trim_left fst clean (S.filter (· ≤ j)) Y.s (by
        intro i hi
        obtain ⟨src,le⟩ := Finset.mem_filter.mp hi
        exact ⟨_,(g.valid x).bar _ (mem_active.mp src).1,h.gap.1 _ src le⟩)
      exact ⟨e,by omega,eh,no,bf⟩
    refine ⟨_,le_refl _,by omega,noSpill_eighteen fst big,?_⟩
    intro i hi
    obtain ⟨src,le⟩ := Finset.mem_filter.mp hi
    have : (Y.s i).stop ≤ a+d := ends.1 _ src le
    omega
  obtain ⟨f,fl,fh,back,after⟩ : ∃ f, 11*d ≤ f ∧ f ≤ 21*d ∧
      NoSpill (nextRoots T hn) (invRev Y.w) (Y.w.length-(a+z*v+B)) B f ∧
      ∀ i ∈ S.filter (j < ·), ((Y.s i).reflect Y.w.length).stop+10*d ≤ Y.w.length-(a+z*v+B)+f := by
    rcases h.clean with full|ends
    · have backClean := (full z le_rfl).mirror (by decide) rev
      obtain ⟨f,fl,fh,no,af⟩ := trim_left rev backClean (S.filter (j < ·))
          (fun i => (Y.s i).reflect Y.w.length) (by
        intro i hi
        obtain ⟨src,le⟩ := Finset.mem_filter.mp hi
        have bar := (g.valid x).bar _ (mem_active.mp src).1
        exact ⟨_,bar.mirror g.rules.selected,(GapShield.reflect_lt last bar).mpr (h.gap.2 _ src le)⟩)
      exact ⟨f,by omega,fh,no,af⟩
    refine ⟨_,le_refl _,by omega,noSpill_eighteen rev big,?_⟩
    intro i hi
    obtain ⟨src,le⟩ := Finset.mem_filter.mp hi
    have : a+z*v+B ≤ (Y.s i).start+d := ends.2 _ src le
    have ib : (Y.s i).stop ≤ Y.w.length := ((g.valid x).bar _ (mem_active.mp src).1).bound
    rw [Span.end_refl ib]
    omega
  refine ⟨e,f,?_⟩
  suffices ∃ s, ClearCopy O Y S j (a+e) (z*v+B-(e+f)) s by
    obtain ⟨s,cp⟩ := this
    exact ⟨s,⟨⟨el,eh⟩,⟨fl,fh⟩,front,back⟩,cp⟩
  apply (g.reach x).clear_copy g.rules (by omega) (show _ < Y.w.length by omega)
  · intro i hi ij
    have cut : (Y.s i).stop+10*d ≤ a+e := before _ (Finset.mem_filter.mpr ⟨hi,ij⟩)
    refine ⟨a+e-10*d,?_,show (Y.s i).stop ≤ _ by omega⟩
    have gate := ClearGate.part (a:=a+e-10*d) fst
      (by dsimp;omega) (by dsimp [Span.stop];omega)
    rwa [Nat.sub_add_cancel (by omega)] at gate
  · intro i hi ji
    have cut := after _ (Finset.mem_filter.mpr ⟨hi,ji⟩)
    have ib : (Y.s i).stop ≤ Y.w.length := ((g.valid x).bar _ (mem_active.mp hi).1).bound
    rw [Span.end_refl ib] at cut
    refine ⟨_,ClearGate.part last (by dsimp;omega) (by dsimp [Span.stop];omega),?_⟩
    change _ ≤ (Y.s i).start
    omega

/- In a residual seam, the earlier translate cannot enter the right
short piece and the later cannot enter the left piece. -/
set_option maxHeartbeats 800000 in
private theorem distinct_in_seam {F : Roots (Fin m × Bool)} {c : ℕ}
    (seam : Seam F U M V) (first : Bar F (U++M++V) d ⟨a,B⟩)
    (last : Bar F (U++M++V) d ⟨c,B⟩) (big : 30*d < B)
    (left : U.length ≤ a) (right : c+B ≤ U.length+M.length)
    (sep : a+21*d < c) : False := by
  have pos := first.pos
  obtain ⟨_,x,cx,px,rx⟩ := first
  obtain ⟨_,y,cy,py,ry⟩ := last
  change Run _ x a (a+B) at rx
  change Run _ y c (c+B) at ry
  rcases seam with (small|⟨A,C,rfl,fa,fc⟩)|⟨A,G,C,rfl,fa,fc,z,l,r,cz,rz,le,ge,_,_⟩
  · have := inside small cx rx.toReads
    omega
  · have p := inside (P:=U) (Q:=C++V) fa cx
      (show Reads (U++A++(C++V)) x a (a+B) from by simpa only [List.append_assoc] using rx.toReads)
    have q := inside (P:=U++A) (Q:=V) fc cy
      (show Reads (U++A++C++V) y c (c+B) from by simpa only [List.append_assoc] using ry.toReads)
    simp only [List.length_append] at right p q
    omega
  have side (w : Line (Fin m × Bool)) (cw : F.family.current w) (b : ℕ)
      (r₀ : Run (U++(A++G++C)++V) w b (b+B))
      (pw : w.p=d) (lo : U.length ≤ b) (hi : b+B ≤ U.length+(A++G++C).length) :
      l ≤ b+10*w.p ∧ b+B ≤ r+10*w.p := by
    have p := inside (P:=U) (Q:=G++C++V) fa cw
      (show Reads (U++A++(G++C++V)) w b (b+B) from by simpa only [List.append_assoc] using r₀.toReads)
    have q := inside (P:=U++A++G) (Q:=V) fc cw
      (show Reads (U++A++G++C++V) w b (b+B) from by simpa only [List.append_assoc] using r₀.toReads)
    simp only [List.length_append] at p q hi
    omega
  have ax := side x cx _ rx px left (by omega)
  have ay := side y cy _ ry py (by omega) right
  have same (w : Line (Fin m × Bool)) (cw : F.family.current w) (b : ℕ)
      (r₀ : Run (U++(A++G++C)++V) w b (b+B))
      (room : max b l + 11*w.p ≤ min (b+B) r) : b=l := by
    have agr := r₀.common rz.toReads (l:=max b l) (r:=min (b+B) r)
      (by omega) (by omega) (by omega) (by omega)
    have wz : w=z := by
      by_contra ne
      have := (overlap cw cz ne agr).1
      omega
    subst w
    have := z.pos
    have := r₀.contains rz.toReads (by omega) (by omega)
    have := rz.contains r₀.toReads (by omega) (by omega)
    omega
  have xz := same x cx _ rx (by omega)
  have yz := same y cy _ ry (by omega)
  omega

/-- No two distinct bars of these widths can be contained in the seam.
The kept interval includes both blockers even for a bar at its edge. -/
private theorem no_pair (h : AtCut T hn Y S q v j a d B z)
    (tr : Trims T hn Y a (a+z*v) B d e f)
    (cp : ClearCopy O Y S j (a+e) (z*v+B-(e+f)) s)
    (word : O.w = U++M++V) (seam : Seam (nextRoots T hn) U M V)
    (extra : 30*d < B ∨ SplitCenter (nextRoots T hn) M)
    (i r : ℕ) (ir : i < r) (rz : r ≤ z)
    (lo : 21*d ≤ i*v) (hi : r*v + 21*d ≤ z*v)
    (left : U.length ≤ s+(i*v-e)) (right : s+(r*v-e)+B ≤ U.length+M.length) :
    False := by
  have pos := h.pos
  have big := h.wide
  have := tr.lo
  have := tr.hi
  have gap := h.step
  have sep := Nat.mul_lt_mul_of_pos_right ir (show 0 < v by omega)
  have shift := Nat.mul_le_mul_right v (show i+1 ≤ r by omega)
  rw [Nat.succ_mul] at shift
  have first := cp.bar (h.bars i (ir.le.trans rz)) (by omega) (by omega)
  have last := cp.bar (h.bars r rz) (by omega) (by omega)
  rw [word] at first last
  rcases extra with large|split
  · apply distinct_in_seam seam first last large <;> omega
  apply split.not_pair first last <;> dsimp only [Span.stop] <;> omega

/-- In the left orientation the fourth and fifth translates are on the seam. -/
theorem six_left (h : AtCut T hn Y S q v j a d B 5)
    (tr : Trims T hn Y a (a+5*v) B d e f)
    (cp : ClearCopy O Y S j (a+e) (5*v+B-(e+f)) s)
    (word : O.w = U++M++V) (seam : Seam (nextRoots T hn) U M V)
    (early : U.length < s+(2*v+B-22*d))
    (late : s+(5*v+B-(e+f)) ≤ U.length+M.length) : False := by
  have big := h.wide
  have := tr.lo
  have := tr.hi
  have gap := h.step
  apply h.no_pair tr cp word seam (.inl (h.extra (by decide))) 3 4 (by decide) (by decide) <;> omega

/-- In the right orientation take the second and third translates. -/
theorem six_right (h : AtCut T hn Y S q v j a d B 5)
    (tr : Trims T hn Y a (a+5*v) B d e f)
    (cp : ClearCopy O Y S j (a+e) (5*v+B-(e+f)) s)
    (word : O.w = U++M++V) (seam : Seam (nextRoots T hn) U M V)
    (late : s+(5*v+B-(e+f)) < (O.w.length-V.length)+(2*v+B-22*d))
    (early : U.length ≤ s) : False := by
  have big := h.wide
  have := tr.lo
  have := tr.hi
  have gap := h.step
  rw [word,List.length_append,List.length_append] at late
  apply h.no_pair tr cp word seam (.inl (h.extra (by decide))) 1 2 (by decide) (by decide) <;> omega

/-- With eight translates, the arm bounds at both ends leave the
fourth and fifth bars wholly inside the seam. -/
theorem eight (h : AtCut T hn Y S q v j a d B 7)
    (tr : Trims T hn Y a (a+7*v) B d e f)
    (cp : ClearCopy O Y S j (a+e) (7*v+B-(e+f)) s)
    (word : O.w = U++M++V) (seam : Seam (nextRoots T hn) U M V)
    (split : SplitCenter (nextRoots T hn) M)
    (early : U.length < s+(2*v+B-22*d))
    (late : s+(7*v+B-(e+f)) < (O.w.length-V.length)+(2*v+B-22*d)) : False := by
  have big := h.wide
  have := tr.lo
  have := tr.hi
  have gap := h.step
  rw [word,List.length_append,List.length_append] at late
  apply h.no_pair tr cp word seam (.inr split) 3 4 (by decide) (by decide) <;> omega

end AtCut
end Burnside253.Paths.Track
end

-- Burnside253/ClearKeepArm
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! Arm bounds for a kept interval. An active predecessor allows the
two-separator argument. When the predecessor is absent the prefix itself
is unchanged, so the common arm cannot even enter the window. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows WindowTurn Hub
open Square (Span Bar)
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
variable {m n k N j c w s a d B z e f : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p : ℕ → ℕ} {O Y : Config m} {A : Chain}
    {g : Cube T (withRoots T) one N p O}
    {F G U M V W X Z : Wd m}

namespace ClearCopy
variable {S : Finset ℕ}

theorem no_previous (cp : ClearCopy O Y S j c w s)
    (missing : ∀ i ∈ S, j < i) (in_word : U <+: O.w)
    (ml : ¬ ReachesLeft Y.w U F) (inside : F.length ≤ c+w) :
    U.length ≤ F.length := by
  by_contra! long
  have copy := cp.prefix_same missing
  have left := List.take_prefix (c+w+1) Y.w
  have right : Y.w.take (c+w+1) <+: O.w := by rw [copy];exact List.take_prefix _ _
  have bound := cp.bound
  have hi : F.length < (Y.w.take (c+w+1)).length := by rw [List.length_take];omega
  apply ml
  rcases le_total U.length (Y.w.take (c+w+1)).length with le|ge
  · exact ⟨U,(List.prefix_of_prefix_length_le in_word right le).trans left,
      List.prefix_refl _,long⟩
  exact ⟨_,left,List.prefix_of_prefix_length_le right in_word ge,hi⟩

theorem no_next (cp : ClearCopy O Y S j c w s)
    (missing : ∀ i ∈ S, i ≤ j) (in_word : V <:+ O.w)
    (mr : ¬ ReachesRight Y.w V G) (inside : c + G.length ≤ Y.w.length) :
    V.length ≤ G.length := by
  by_contra! long
  have copy := cp.suffix_same missing
  have left := List.drop_suffix (c-1) Y.w
  have right : Y.w.drop (c-1) <:+ O.w := by rw [copy];exact List.drop_suffix _ _
  have pos := cp.pos
  have hi : G.length < (Y.w.drop (c-1)).length := by rw [List.length_drop];omega
  apply mr
  rcases le_total V.length (Y.w.drop (c-1)).length with le|ge
  · exact ⟨V,(List.suffix_of_suffix_length_le in_word right le).trans left,
      List.suffix_refl _,long⟩
  exact ⟨_,left,List.suffix_of_suffix_length_le right in_word ge,hi⟩

end ClearCopy

namespace Records

theorem kept_left [Burnside253.Paths.Hub.Stable T] (h : Records g A) (ix : Index (nextRoots T one) N p O)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (fixed : X ∈ Decided.fixedWords T) (pre : U <+: X) (src : U <+: O.w)
    (stream : Stream53 T one W) (eq : Y.w = F++ten W++G)
    (ml : ¬ ReachesLeft Y.w U F)
    (cut : AtCut T one Y (active N (Incoming.solve A n)) F.length W.length j a d B z)
    (hz : 2 ≤ z)
    (tr : Trims T one Y a (a+z*W.length) B d e f)
    (cp : ClearCopy O Y (active N (Incoming.solve A n)) j (a+e) (z*W.length+B-(e+f)) s) :
    U.length < s+(min (z*W.length+B-(e+f)) (2*W.length+B-22*d)) := by
  have lo := cut.lo
  have ⟨el,eh⟩ := tr.lo
  have ⟨fl,fh⟩ := tr.hi
  have big := cut.wide
  have gap := cut.step
  have space := Nat.mul_le_mul_right W.length hz
  by_cases act : ∃ i ∈ active N (Incoming.solve A n), i ≤ j
  · obtain ⟨i,hi,before⟩ := act
    have fst := cut.bars 0 (by omega)
    have mid := cut.bars 1 (by omega)
    simp only [zero_mul,one_mul,add_zero] at fst mid
    have space := Nat.mul_le_mul_right W.length hz
    have high := cut.hi
    by_cases two : z = 2
    · subst z
      have res := h.three_left ix tg fixed pre src stream eq cp hi
        before fst mid (cut.bars 2 hz) lo high eh fh tr.front tr.back big gap le_rfl
      omega
    have move := Nat.mul_le_mul_right W.length (show 3 ≤ z by omega)
    have rev : Bar (nextRoots T one) (FreeGroup.invRev Y.w) d
        ⟨Y.w.length-(a+2*W.length+B),B⟩ := (cut.bars 2 hz).mirror (D:=withRoots T) rfl
    have res := h.three_left ix tg fixed pre src stream eq cp hi before fst mid
      (cut.bars 2 hz) lo (by omega) eh (f:=11*d) (by omega)
      tr.front (noSpill_eighteen rev big) big gap (by omega)
    omega
  have miss : ∀ i ∈ active N (Incoming.solve A n), j < i :=
    fun i hi => lt_of_not_ge (fun ij => act ⟨i,hi,ij⟩)
  have short := cp.no_previous miss src ml (by omega)
  have := cp.first miss
  omega

theorem kept_right [Burnside253.Paths.Hub.Stable T] (h : Records g A) (ix : Index (nextRoots T one) N p O)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (lb : 144 ≤ n) (fixed : Z ∈ Decided.fixedWords T) (suf : V <:+ Z) (src : V <:+ O.w)
    (stream : Stream53 T one W) (eq : Y.w = F++ten W++G)
    (mr : ¬ ReachesRight Y.w V G)
    (cut : AtCut T one Y (active N (Incoming.solve A n)) F.length W.length j a d B z)
    (hz : 2 ≤ z)
    (tr : Trims T one Y a (a+z*W.length) B d e f)
    (cp : ClearCopy O Y (active N (Incoming.solve A n)) j (a+e) (z*W.length+B-(e+f)) s) :
    s+(z*W.length+B-(e+f)) < (O.w.length-V.length)+(min (z*W.length+B-(e+f)) (2*W.length+B-22*d)) := by
  have high := cut.hi
  have big := cut.wide
  have gap := cut.step
  have space := Nat.mul_le_mul_right W.length hz
  have ⟨el,eh⟩ := tr.lo
  have ⟨fl,fh⟩ := tr.hi
  have big := cut.wide
  have gap := cut.step
  have space := Nat.mul_le_mul_right W.length hz
  by_cases act : ∃ i ∈ active N (Incoming.solve A n), j < i
  · obtain ⟨i,hi,after⟩ := act
    let t := z-2
    have et : t+2=z := by unfold t;omega
    have ez : z*W.length = t*W.length+2*W.length := by rw [←Nat.add_mul,et]
    have mid := cut.bars (t+1) (by omega)
    rw [Nat.succ_mul,← Nat.add_assoc] at mid
    have last := cut.bars z le_rfl
    rw [ez,← Nat.add_assoc] at last
    have lo := cut.lo
    have back := tr.back
    rw [ez,← Nat.add_assoc] at back
    by_cases two : z = 2
    · have te : t*W.length=0 := by rw [show t=0 by unfold t;omega,zero_mul]
      have front : NoSpill (nextRoots T one) Y.w (a+t*W.length) B e := by
        rw [te,add_zero]
        exact tr.front
      have res := h.three_right ix tg lb fixed suf src stream eq cp hi after (cut.bars t (by omega))
        mid last (by omega) (by omega) eh fh front back big gap (by omega) (by omega)
      omega
    have move := Nat.mul_le_mul_right W.length (show 3 ≤ z by omega)
    have res := h.three_right ix tg lb fixed suf src stream eq cp hi after (cut.bars t (by omega))
      mid last (by omega) (by omega) (e:=11*d) (by omega) fh
      (noSpill_eighteen (cut.bars t (by omega)) big) back big gap (by omega) (by omega)
    omega
  have miss : ∀ i ∈ active N (Incoming.solve A n), i ≤ j :=
    fun i hi => Nat.le_of_not_gt (fun ji => act ⟨i,hi,ji⟩)
  have len : Y.w.length = F.length+10*W.length+G.length := by
    rw [eq,List.length_append,List.length_append,ten,length_flatten_replicate]
  have short := cp.no_next miss src mr (by omega)
  have := cp.last miss
  have old := cp.oldBound
  omega

end Records
end Burnside253.Paths.Track
end

-- Burnside253/ClearNone
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Excluding the internal turns from the two geometric cut bounds.
This part needs the short-source bound, with arbitrary input state. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Descending (State)
open Burnside253.Step (withRoots)
open Square (Span Bar)
variable {m n k N i j h a b c d q r B s u t : ℕ}
    {T : TowerFull m n 10 0 (k : ℕ∞)} {one : 1 ≤ n} {D : RankData m}
    {p : ℕ → ℕ} {O Y : Config m} {x : State} {F G W U M V X Z : Wd m}
    {g : Cube T D one N p O}


theorem Cube.inner_empty (g : Cube T D one N p O)
    (hw : Primitive W) (eq : (g.v x).w = F++ten W++G)
    (count : (innerTurns N (g.v x) x F.length W.length).card ≤ 2)
    (small : innerTurns N (g.v x) x F.length W.length ⊆ g.shortActive x)
    (miss : ∀ i ∈ innerTurns N (g.v x) x F.length W.length, ¬g.mark x i 45)
    (ix : Index (nextRoots T one) N p O)
    (lb : 191 ≤ n) (cost : Cube.ShortCost g U M) (fitL : Fits (nextRoots T one).set (n+44) U)
    (fitR : Fits (nextRoots T one).set (n+44) V)
    (word : O.w = U++M++V)
    (seam : Seam (nextRoots T one) U M V)
    (bound : CutLimits T one O (g.v x) (active N x) U M F.length W.length) :
    innerTurns N (g.v x) x F.length W.length = ∅ := by
  by_contra ne
  have someTurn := Finset.nonempty_iff_ne_empty.mpr ne
  obtain ⟨r,hit,wide⟩ := g.inner_wide hw eq count someTurn
  have inside := (mem_innerTurns.mp hit).1
  have ord := (g.valid x).toOrdered
  obtain ⟨a,run,mk⟩ := eight_broad hw eq inside wide
  obtain ⟨i,j,pair,l,w⟩ := run.outer ord count someTurn
  have pos := (mem_active.mp pair.left).1.1
  have big {t} (inr : t ∈ innerTurns N (g.v x) x F.length W.length)
      (side : OpenBefore g x t ∨ OpenAfter g x t) :=
    g.strong_source lb cost fitL fitR word (small inr) (miss _ inr) side

  rcases run.gap_cases wide.1 mk pair (small l) (small w) with
    ⟨op,src⟩|⟨op,src⟩|⟨op,src⟩|⟨lt,op,oq,side⟩
  · exact bound.six_left src pair.left (by omega) (big l (.inl op)).meets.2
  · exact bound.six_right src pair.right le_rfl (big w (.inr op)).meets.1
  · exact bound.six_right src pair.left le_rfl (big l (.inr op)).meets.1
  obtain ⟨a,b⟩ := strong_pair ix g.pin_start word seam
    (mem_active.mp pair.left).1 (mem_active.mp pair.right).1 lt (big l (.inl op)) (big w (.inr oq))
  rcases side with src|src
  · exact bound.three_left src pair.left (by omega) a
  exact bound.three_right src pair.right le_rfl b

end Burnside253.Paths.Track
end

-- Burnside253/ClearArmAuto
section
-- SPDX-License-Identifier: GPL-3.0-only




/-! Close both window reductions starting only from the stream bound
of 52 periods and a missed power in a prepared product. -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
open Square (Span Bar)
open Track
variable {m n k N i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p : ℕ → ℕ} {O Y : Config m} {A : Chain}
    {g : Cube T (withRoots T) one N p O}
    {F G U V W X Z M : Wd m}

theorem Hub.Stream32.short {y : Line (Fin m × Bool)} {a b : ℕ}
    (stream : Stream32 T one W) (eq : X = F++ten W++G)
    (cy : (nextRoots T one).family.current y) (rd : Reads X y a b)
    (lo : F.length ≤ a) (hi : b ≤ F.length+10*W.length) :
    b ≤ a+31*y.p := by
  apply Nat.le_of_lt_succ
  exact stream_short_of (cost:=fun p => 31*p+1)
    (by intro v h P pw pv; exact Nat.lt_succ_of_le (stream.width h pw pv)) eq cy rd lo hi

theorem Hub.Stream53.inner {x : Descending.State}
    (stream : Stream53 T one W) (eq : (g.v x).w = F++ten W++G) :
    innerTurns N (g.v x) x F.length W.length ⊆ g.shortActive x := by
  intro i hit
  obtain ⟨⟨on,lo,hi⟩,bit⟩ := mem_innerTurns.mp hit
  refine Cube.mem_shortActive.mpr ⟨⟨on,bit⟩,lt_of_not_ge fun big => ?_⟩
  have full := Marked.of_long (j:=50) ((g.valid x).bar _ on) big
  obtain ⟨q,mq,_,sp⟩ := (rich_iff_mark.mpr (full.weaken (d:=5))).hit
  rw [sp] at lo hi
  have e : (Square.span q).stop = q.stop := Nat.add_sub_of_le (Marks.mem_iff.mp mq).run.order
  change (Square.span q).stop < _ at hi
  rw [e] at hi
  exact stream.2 eq q mq lo hi
end Burnside253.Paths
end

-- Burnside253/ClearCells
section
-- SPDX-License-Identifier: GPL-3.0-only




/-! A copy inside a tenth power without internal active images.
Two actual ten-period guards suffice. Each may be chosen independently. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Descending (State)
open FreeGroup (invRev)
variable {m n k N a b c d i j r s t u w q : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {D : RankData m} {p : ℕ → ℕ} {O Y : Config m} {x : State}
    {S : Finset ℕ} {F G W Z : Wd m}

/-- Restrict the copied region and keep both blocking letters. -/
theorem ClearCopy.trim (cp : ClearCopy O Y S j c w s) (lo : c ≤ a) (hi : a+b ≤ c+w) :
    ClearCopy O Y S j a b (s+(a-c)) := by
  have sp := cp.oldPos
  have yp := cp.pos
  have ob := cp.oldBound
  have yb := cp.bound
  refine ⟨by omega,by omega,by omega,by omega,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i le
    have eq := cp.letter (a-c+i) (by omega)
    rwa [show c-1+(a-c+i)=a-1+i by omega,
      show s-1+(a-c+i)=s+(a-c)-1+i by omega] at eq
  · intro i hi ij
    exact (cp.left _ hi ij).trans_le (by omega)
  · intro i hi ji
    exact lt_of_le_of_lt (by omega) (cp.right _ hi ji)
  · intro left
    have := cp.first left
    omega
  · intro right
    have := cp.last right
    omega
  · intro left
    have := cp.first left
    have h := congrArg (List.take (a+b+1)) (cp.prefix_same left)
    simp only [List.take_take,Nat.min_eq_left (by omega : a+b+1 ≤ c+w+1),
      Nat.min_eq_left (by omega : a+b+1 ≤ s+w+1)] at h
    rwa [show s+(a-c)=a by omega]
  · intro right
    have h := congrArg (List.drop (a-c)) (cp.suffix_same right)
    rwa [List.drop_drop,List.drop_drop,show c-1+(a-c)=a-1 by omega,
      show s-1+(a-c)=s+(a-c)-1 by omega] at h

/-- Every subreading of the window on a current line is shorter than
two turns of the window. The subreading need not be maximal. -/
theorem window_less_two (ha : NewFree T W) (old : Y.w ∈ T.Can k)
    (eq : Y.w = F++ten W++G) {y : Line (Fin m × Bool)}
    (cy : (nextRoots T one).family.current y)
    (rd : Reads Y.w y a b) (lo : F.length ≤ a) (hi : b ≤ F.length+10*W.length) :
    b < a+2*W.length := by
  obtain ⟨V,hv,r,rfl⟩ := cy
  let P := Transport.part Y.w a b
  have size : P.length = b-a := Transport.size rd.bound
  have pw : FracPower W P := by
    apply fracPower_of_letters ha.1.length_pos (ρ:=a-F.length)
    intro j hj
    rw [size] at hj
    unfold P
    rw [Transport.part,List.getElem?_take_of_lt hj,List.getElem?_drop,eq,
      show a+j=F.length+(a-F.length+j) by omega,at_middle _ _ _
        (by rw [ten,length_flatten_replicate];omega),ten,Sec72.getElem?_pow (by omega)]
  have pv : FracPower V P := by
    apply fracPower_of_letters ((nextRoots T one).primitive _ hv).length_pos (ρ:=r+a)
    intro j hj
    rw [size] at hj
    unfold P
    rw [Transport.part,List.getElem?_take_of_lt hj,List.getElem?_drop,
      rd.at_pos _ (by omega) (by omega),lineOf_pw,Nat.add_assoc]
  have := (ha.stream_bounds one old ⟨F,G,eq.symm⟩ hv pw pv).2
  omega

namespace Cube
variable (g : Cube T D one N p O)

/-- Input and output coordinates between two guards after the
external active images have been excluded from their positions. -/
theorem clear_between (ha : NewFree T W)
    (eq : (g.v x).w = F++ten W++G)
    (none : innerTurns N (g.v x) x F.length W.length = ∅)
    (first : ClearGate (nextRoots T one) (g.v x).w a b)
    (last : ClearGate (nextRoots T one) (g.v x).w c d)
    (left : F.length+2*W.length ≤ a) (right : d ≤ F.length+8*W.length)
    (ordered : b ≤ c) :
    ∃ j s, j ≤ N ∧ ClearCopy O (g.v x) (active N x) j b (c-b) s := by
  have valid := g.valid x
  obtain ⟨j,hj,l,r⟩ := valid.toOrdered.window_split none
  obtain ⟨ab,_⟩ := first.bounds
  obtain ⟨cd,bd⟩ := last.bounds
  have pos := ha.1.length_pos
  have early : ∀ i ∈ active N x, i ≤ j → ((g.v x).s i).stop ≤ a := by
    intro i hi ij
    have on := (mem_active.mp hi).1
    have start := l i on ij
    by_contra! bad
    obtain ⟨_,y,cy,_,run⟩ := valid.bar i on
    have rd := run.toReads.restrict (a:=F.length) (b:=F.length+2*W.length)
      start (by omega) (by omega)
    exact lt_irrefl _ (window_less_two ha valid.can eq cy rd le_rfl (by omega))
  have late : ∀ i ∈ active N x, j < i → d ≤ ((g.v x).s i).start := by
    intro i hi ji
    have stop := r _ hi ji
    by_contra! bad
    obtain ⟨_,y,cy,_,run⟩ := valid.bar i (mem_active.mp hi).1
    have rd := run.toReads.restrict (a:=F.length+8*W.length) (b:=F.length+10*W.length)
      (by omega) (by omega) stop
    have := window_less_two ha valid.can eq cy rd (by omega) le_rfl
    omega
  obtain ⟨s,copy⟩ := (g.reach x).clear_copy (j:=j) (c:=b) (w:=c-b) g.rules
    (by omega) (by omega) (fun i hi ij => ⟨a,first,early i hi ij⟩)
    (fun i hi ji => ⟨d,by rwa [Nat.add_sub_of_le ordered],late i hi ji⟩)
  exact ⟨j,s,hj,copy⟩

end Cube
end Burnside253.Paths.Track
end

-- Burnside253/ClearCellsRigid
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! A rigid shift blocks both external images already at the first
and last cells. The guards in cells 1 and 7 (numbered from zero) leave
all five cells numbered 2 through 6, with their two outside letters. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Descending (State)
open FreeGroup (invRev)
variable {m n k N a b c d i j r s t u w q : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {D : RankData m} {p : ℕ → ℕ} {O Y : Config m} {x : State}
    {S : Finset ℕ} {F G W Z : Wd m}

namespace Cube
variable (g : Cube T D one N p O)

theorem rigid_gates (hp : 0 < W.length) (phase : r ≤ W.length)
    (rigid : Rigid (nextRoots T one) (W.rotate r))
    (eq : (g.v x).w = F++ten W++G)
    (none : innerTurns N (g.v x) x F.length W.length = ∅) :
    ∃ j a b c d s, j ≤ N ∧
      ClearGate (nextRoots T one) (g.v x).w a b ∧
      ClearGate (nextRoots T one) (g.v x).w c d ∧
      F.length+r+W.length ≤ a ∧ b ≤ F.length+r+2*W.length ∧
      F.length+r+7*W.length ≤ c ∧ d ≤ F.length+r+8*W.length ∧
      (∀ i ∈ active N x, i ≤ j → ((g.v x).s i).stop < F.length+r+W.length) ∧
      (∀ i ∈ active N x, j < i → F.length+r+8*W.length < ((g.v x).s i).start) ∧
      ClearCopy O (g.v x) (active N x) j b (c-b) s := by
  have valid := g.valid x
  obtain ⟨j,hj,left,right⟩ := valid.toOrdered.window_split none
  have cells := nine_shifts F G W hp phase
  unfold ten at eq
  rw [←eq] at cells
  have len : (g.v x).w.length = F.length+10*W.length+G.length := by
    rw [eq,List.length_append,List.length_append,length_flatten_replicate]
  have early : ∀ i ∈ active N x, i ≤ j → ((g.v x).s i).stop < F.length+r+W.length := by
    intro i hi ij
    have on := (mem_active.mp hi).1
    obtain ⟨_,y,cy,_,run⟩ := valid.bar i on
    have start := left i on ij
    by_contra! bad
    exact cells.not_line rigid (i:=0) (by simp [shifts]) cy run.toReads
      (by simp only [Grid.lo,shifts];omega) (by simp only [Grid.hi,Grid.lo,shifts];omega)
  have late : ∀ i ∈ active N x, j < i → F.length+r+8*W.length < ((g.v x).s i).start := by
    intro i hi ji
    obtain ⟨_,y,cy,_,run⟩ := valid.bar i (mem_active.mp hi).1
    have stop := right i hi ji
    by_contra! bad
    exact cells.not_line rigid (i:=8) (by simp [shifts]) cy run.toReads bad
      (by simp only [Grid.hi,Grid.lo,shifts];omega)
  obtain ⟨u,a,cu,la,ha,ra⟩ := cells.pin rigid (i:=1) (by simp [shifts])
    (by simp only [Grid.hi,Grid.lo,shifts];omega)
  obtain ⟨v,c,cv,lc,hc,rc⟩ := cells.pin rigid (i:=7) (by simp [shifts])
    (by simp only [Grid.hi,Grid.lo,shifts];omega)
  simp only [Grid.hi,Grid.lo,shifts] at la ha lc hc
  let b := a+10*u.p
  let d := c+10*v.p
  have ab : ClearGate (nextRoots T one) (g.v x).w a b := ⟨u,cu,rfl,ra⟩
  have cd : ClearGate (nextRoots T one) (g.v x).w c d := ⟨v,cv,rfl,rc⟩
  have bt : b ≤ c := by unfold b;omega
  have bp := ab.bounds.1
  have de : d ≤ F.length+r+8*W.length := by unfold d;omega
  obtain ⟨s,cp⟩ := (g.reach x).clear_copy (j:=j) (c:=b) (w:=c-b) g.rules
    (by omega) (by omega)
    (fun i hi ij => ⟨a,ab,by have := early i hi ij;omega⟩)
    (fun i hi ji => ⟨d,by rwa [Nat.add_sub_of_le bt],de.trans (late i hi ji).le⟩)
  exact ⟨j,a,b,c,d,s,hj,ab,cd,by omega,by unfold b;omega,lc,de,early,late,cp⟩

theorem clear_rigid (hp : 0 < W.length) (phase : r ≤ W.length)
    (rigid : Rigid (nextRoots T one) (W.rotate r))
    (eq : (g.v x).w = F++ten W++G)
    (none : innerTurns N (g.v x) x F.length W.length = ∅) :
    ∃ j s, j ≤ N ∧ ClearCopy O (g.v x) (active N x) j
      (F.length+r+2*W.length) (5*W.length) s := by
  obtain ⟨j,a,b,c,d,s,hj,_,_,_,lo,hi,_,_,_,cp⟩ := g.rigid_gates hp phase rigid eq none
  exact ⟨j,_,hj,cp.trim lo (by omega)⟩

end Cube
end Burnside253.Paths.Track
end

-- Burnside253/SideFaceStrong
section
-- SPDX-License-Identifier: GPL-3.0-only




/-! The position of a guarded copy is fixed by either half-state.
The equalities involve lengths only and are stable under trimming. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open FreeGroup (invRev)
open Square (Bar Span)
open Descending (State)
variable {m n k N j i z c w s a b u v e : ℕ}
    {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {one : 1 ≤ n} {O Z Y C : Config m} {p : ℕ → ℕ} {x : State}

def beforeIndex (x : State) (j : ℕ) : State := fun i => if i ≤ j then x i else false

theorem active_beforeIndex (N j : ℕ) (x : State) :
    active N (beforeIndex x j) = (active N x).filter (· ≤ j) := by
  ext i
  by_cases h : i ≤ j <;> simp [beforeIndex,h]

theorem active_fromIndex (N j : ℕ) (x : State) :
    active N (fromIndex x (j+1)) = (active N x).filter (j < ·) := by
  ext i
  by_cases h : j < i <;> simp [fromIndex,h,show j+1 ≤ i ↔ j < i by omega]

structure StrongCopy (g : Cube T D one N p O) (x : State) (j c w s : ℕ) : Prop
    extends ClearCopy O (g.v x) (active N x) j c w s where
  shiftL : s + (g.v (beforeIndex x j)).w.length = c + O.w.length
  shiftR : s + (g.v x).w.length = c + (g.v (fromIndex x (j+1))).w.length

namespace StrongCopy
variable {g : Cube T D one N p O}

theorem trim (cp : StrongCopy g x j c w s) (lo : c ≤ a) (hi : a+b ≤ c+w) :
    StrongCopy g x j a b (s+(a-c)) :=
  ⟨cp.toClearCopy.trim lo hi,by have := cp.shiftL;omega,by have := cp.shiftR;omega⟩

/-- The face coordinate supplied by the single turn uses the same
translation as the guarded copy, even when they use different guards. -/
theorem left_face (cp : StrongCopy g x j c w s)
    (hz : z ∈ active N x)
    (first : ClearGate (nextRoots T one) (g.v x).w u v)
    (second : ClearGate (nextRoots T one) (g.v x).w b e)
    (left : ((g.v x).s z).stop ≤ u) (gap : v ≤ b)
    (right : ∀ i ∈ active N x, z < i → e ≤ ((g.v x).s i).start)
    (zj : z ≤ j) (last : ∀ i ∈ active N x, i ≤ j → i ≤ z) :
    ∃ f a π, LeftFace T one O (g.v x) z f a π (b+1) ∧ a < v ∧
      ExactFace T D one O (g.v x) (g.v (Cube.patch z false true false)) z (p z) f a π (b+1) ∧
      π + c = s + a := by
  obtain ⟨f,a,π,face,early,ex⟩ := g.left_face_exact hz first second left gap right
  refine ⟨f,a,π,face,early,ex,?_⟩
  obtain ⟨C,r,bound,_,keep,align,_⟩ :=
    g.face_suffix hz second (left.trans (first.bounds.1.le.trans gap)) right
  have same : C = g.v (beforeIndex x j) := by
    have eq : active N (beforeIndex x j) = (active N x).filter (· ≤ z) := by
      rw [active_beforeIndex]
      ext i
      simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨h.1,last _ h.1 h.2⟩,fun h => ⟨h.1,h.2.trans zj⟩⟩
    have l := g.reach (beforeIndex x j)
    rw [eq] at l
    exact r.unique g.rules l
  have shift := cp.shiftL
  rw [←same] at shift
  rw [keep] at align
  obtain ⟨f₀,c₀,cut,e₁,e₂,_⟩ := ex
  have su := congrArg List.length cut.suffix
  rw [List.length_drop,List.length_drop] at su
  have := first.bounds.1
  have safe := cut.bound
  have pos := cut.pos
  omega
end StrongCopy
end Burnside253.Paths.Track
end

-- Burnside253/SideFaceBalance
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Split the set of activated sites at j, and compare the resulting
four old-rank classes. Cancelling left turns protects the suffix. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open FreeGroup (invRev)
open Square (Bar Span)
open Descending (State)
variable {m n k N j i z c w s a b u v e : ℕ}
    {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {one : 1 ≤ n} {O Z Y C : Config m} {p : ℕ → ℕ} {x : State}
local notation "cv" => T.toTower.cls k

theorem Reach.clear_back {S : Finset ℕ} {Z : Config m}
    (h : Reach T D one N p O S Z) (rules : Rules T D one N p)
    (bound : b < Z.w.length)
    (left : ∀ i ∈ S, i ≤ j →
      ∃ t, ClearGate (nextRoots T one) (invRev Z.w) b t ∧ t ≤ Z.w.length-(Z.s i).stop) :
    ∃ C, Reach T D one N p O (S.filter (j < ·)) C ∧ b < C.w.length ∧
      SamePrefix (invRev Z.w) (invRev C.w) (b+1) := by
  by_cases any : ∃ i ∈ S, i ≤ j
  · obtain ⟨i,hi,le⟩ := any
    have ne : S.Nonempty := ⟨i,hi⟩
    let r := S.min' ne
    have hr : r ∈ S := S.min'_mem ne
    have rj : r ≤ j := le_trans (S.min'_le _ hi) le
    obtain ⟨A,ha,ed⟩ := h.pop rules hr
    obtain ⟨t,gate,early⟩ := left r hr rj
    obtain ⟨same,late⟩ := (ed.side.mirror rules.selected).clear_gate rules.selected gate early
    change b < A.w.length-(A.s r).stop at late
    have rest : ∀ m ∈ S.erase r, m ≤ j →
        ∃ t, ClearGate (nextRoots T one) (invRev A.w) b t ∧ t ≤ A.w.length-(A.s m).stop := by
      intro m hm mj
      have mem := Finset.mem_of_mem_erase hm
      have on := h.on _ mem
      have lt : r < m := lt_of_le_of_ne (S.min'_le _ mem) (Finset.mem_erase.mp hm).1.symm
      have back := ed.right m on lt
      obtain ⟨v,g,lo⟩ := left m mem mj
      have eq : A.w.length-(A.s m).stop = Z.w.length-(Z.s m).stop := Front.same back
      have copy := Front.take11 back (ha.valid.rightRoom on (Finset.notMem_erase _ _) lt)
      change (invRev A.w).take (A.w.length-(A.s m).stop+10*p m) =
        (invRev Z.w).take (Z.w.length-(Z.s m).stop+10*p m) at copy
      rw [←eq] at lo copy
      refine ⟨v,g.copy (c:=v) ?_ le_rfl ?_,lo⟩
      · intro j hj
        have small : j < A.w.length-(A.s m).stop+10*p m := by omega
        rw [←List.getElem?_take_of_lt small,←copy,List.getElem?_take_of_lt small]
      · rw [FreeGroup.invRev_length];omega
    obtain ⟨C,hc,bd,pre⟩ := clear_back ha rules (by omega : b < A.w.length) rest
    have eq : (S.erase r).filter (j < ·) = S.filter (j < ·) := by
      ext a
      simp only [Finset.mem_filter,Finset.mem_erase]
      grind
    rw [eq] at hc
    exact ⟨C,hc,bd,fun u hu => (same u hu).trans (pre u hu)⟩
  · have eq : S.filter (j < ·) = S := by
      ext i
      rw [Finset.mem_filter]
      exact ⟨And.left,fun hi => ⟨hi,lt_of_not_ge (fun le => any ⟨i,hi,le⟩)⟩⟩
    rw [eq]
    exact ⟨Z,h,bound,fun i hi => rfl⟩
termination_by S.card
decreasing_by exact Finset.card_erase_lt_of_mem hr

namespace Cube
variable (g : Cube T D one N p O)

theorem corr_agree (x y : State) (idx : i ≤ N)
    (bits : ∀ t, 0 < t → t ≤ i → x t = y t) : g.corr x (i+1) = g.corr y (i+1) := by
  induction i with
  | zero =>
    have same (a : State) : g.v (fromIndex a (0+1)) = g.v a := by
      apply g.agree
      intro t ht
      exact ite_eq_left ht.1
    unfold corr
    rw [same,same, mul_inv_cancel,mul_inv_cancel]
  | succ i ih =>
    have on : On N (i+1) := ⟨by omega,idx⟩
    have prev := ih (by omega) (fun t lo hi => bits t lo (by omega))
    have eq := g.corr_next x on
    rw [prev,bits (i+1) on.1 le_rfl,←g.corr_next y on] at eq
    exact mul_left_cancel eq

theorem class_balance (x : State) (hj : j ≤ N) :
    cv O.w = cv (g.v (fromIndex x (j+1))).w * (cv (g.v x).w)⁻¹ *
      cv (g.v (beforeIndex x j)).w := by
  have same : g.v (fromIndex (beforeIndex x j) (j+1)) = O := by
    refine Eq.trans ?_ g.start
    apply g.agree
    intro i _
    by_cases lo : i ≤ j
    · simp [fromIndex,zero,show ¬j+1 ≤ i by omega]
    · simp [fromIndex,beforeIndex,zero,lo]
  have eq := g.corr_agree x (beforeIndex x j) hj (fun t _ le => (ite_eq_left le).symm)
  unfold corr at eq
  rw [same] at eq
  calc
    _ = (cv (g.v (beforeIndex x j)).w * (cv O.w)⁻¹)⁻¹ * cv (g.v (beforeIndex x j)).w := by group
    _ = _ := by rw [←eq];group
end Cube
end Burnside253.Paths.Track
end

-- Burnside253/ViewerCost
section
-- SPDX-License-Identifier: GPL-3.0-only




/-! In a single phase previous and current marks have the same period.
Their overlap is strictly shorter than one period. Consequently a
visible length of 32 periods suffices for two intervening separators,
including the 11-period allowance on the unknown right-hand side. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Square (Bar Span)
open Descending (Chain entry live site flat)
open Burnside253.Step (withRoots)
variable {m n k N M u j i d : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {L U Q : Wd m} {O O' : Config m} {p q : ℕ → ℕ}

variable {A B : Chain}
    {g : Cube T (withRoots T) hn N p O} {f : Cube T (withRoots T) hn M q O'}

namespace Records
variable (h : Records g A) (hf : Records f B)
    (ix : Index (nextRoots T hn) N p O) (iy : Index (nextRoots T hn) M q O')
    (ex : O.w = L++U) (ey : O'.w = L++Q)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (tf : ∀ j, live B j → (entry B j).tie = f.priority listCode j)
include h hf ix iy ex ey tg tf

theorem viewer_width32 [Forward ix L.length] [Forward iy L.length] (lb : 191 ≤ n) (fixed : Incoming.ZeroTest B n) (first : FirstTurn N (Incoming.solve A n) i)
    (hu : On N u) (equal : p (u-1) = p u)
    (room : (O.s u).start+32*p u ≤ L.length) (lo : i ≤ j) (hi : j < u) :
    Incoming.Seen A B n j ∧ ¬ Descending.silent A j true ∧
      ∀ a b, ((entry A j).F a (Incoming.solve A n j) b ≤ 46*((entry A j).p:ℤ) ∨
          ∀ l r, (entry A j).F l (Incoming.solve A n j) r ≤ 72*((entry A j).p:ℤ)) →
        (∀ y z, (Incoming.paySite A j true).F y (Incoming.solve A n j) z <
          (Incoming.paySite A j true).F y (!Incoming.solve A n j) z) → False := by
  have pos := first.1.1.trans_le lo
  have common {z : ℕ} (prefixEq : Incoming.PrefixMatch A B z) (hz : j < z) :
      Incoming.Seen A B n j ∧ ¬ Descending.silent A j true ∧
        ∀ a b, ((entry A j).F a (Incoming.solve A n j) b ≤ 46*((entry A j).p:ℤ) ∨
          ∀ l r, (entry A j).F l (Incoming.solve A n j) r ≤ 72*((entry A j).p:ℤ)) →
        (∀ y z, (Incoming.paySite A j true).F y (Incoming.solve A n j) z <
          (Incoming.paySite A j true).F y (!Incoming.solve A n j) z) → False := by
    have seen := prefixEq.seen_all fixed first.1.1 (h.head first) lo hz
    refine ⟨seen,h.sound_through tg hf.force_valid fixed prefixEq first lo hz,
      ?_⟩
    intro a b small low
    rcases small with tiny|row
    · exact prefixEq.seen_bound h.force_valid hf.force_valid fixed (by omega) pos hz seen a b tiny low
    exact prefixEq.seen72 h.force_valid hf.force_valid fixed (by omega) pos hz seen row
  obtain ⟨z,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hu.1.ne'
  rcases h.viewer_tables32 hf ix iy ex ey tg tf hu (by omega) equal room with pref|trim
  · exact common pref hi
  rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|lt
  · have seen := trim.seen h.linear hf.linear fixed first.1.1 (h.head first) lo
    exact ⟨seen,trim.sound h.force_valid hf.force_valid fixed (h.isOn.mpr hu) first.1.1
        first.2.1 lo, trim.wide h.force_valid hf.force_valid fixed (by omega) seen⟩
  exact common trim.pref lt

theorem viewer32 [Forward ix L.length] [Forward iy L.length] (lb : 191 ≤ n) (fixed : Incoming.ZeroTest B n)
    (first : FirstTurn N (Incoming.solve A n) i) (hu : On N u)
    (equal : p (u-1) = p u) (room : (O.s u).start+32*p u ≤ L.length) (lo : i ≤ j) (hi : j < u) :
    Incoming.Seen A B n j ∧ ¬ Descending.silent A j true ∧
      g.Shown (Incoming.solve A n) j := by
  obtain ⟨seen,sound,width⟩ := h.viewer_width32 hf ix iy ex ey tg tf lb fixed first hu equal room lo hi
  exact ⟨seen,sound,h.rich_of_bound ⟨first.1.1.trans_le lo,hi.le.trans hu.2⟩ lb width⟩

end Records
end Burnside253.Paths.Track
end
