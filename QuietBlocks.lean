module
public import Stage19
public import Stage30
public import Stage36
public import Stage41

@[expose] public section

-- Burnside253/QuietCyclic
section
-- SPDX-License-Identifier: GPL-3.0-only


namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Track WindowTurn
open Burnside253.Step (withRoots)
open Decided (fixedWords)
open Descending (Chain entry live)
open FreeGroup (invRev)
variable {m n k N i j t u r q s e w : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {O : Config m} {p : ℕ → ℕ} {A : Chain}
    {X Y Z a b c h F I P Q U V W R D K L M H : Wd m}
    {g : Cube T (withRoots T) hn N p O}

def GateLoc (K b : Wd m) (s : ℕ) : Prop :=
  ∃ L R, K=L++ten b++R ∧ L.length=s

theorem GateLoc.embed (gate : GateLoc K b s)
    (eq : K=F++V++I) (l : F.length≤s) (r : s+10*b.length≤F.length+V.length) :
    ten b <:+: V := by
  obtain ⟨L,R,e,len⟩ := gate
  have total := congrArg List.length (eq.symm.trans e)
  simp only [List.length_append,ten,length_flatten_replicate] at total
  obtain ⟨U,u⟩ := List.prefix_of_prefix_length_le
    (show F <+: K from ⟨V++I,by rw [eq,List.append_assoc]⟩)
    (show L <+: K from ⟨ten b++R,by rw [e,List.append_assoc]⟩) (by omega)
  obtain ⟨W,w⟩ := List.suffix_of_suffix_length_le
    (show I <:+ K from ⟨F++V,eq.symm⟩)
    (show R <:+ K from ⟨L++ten b,e.symm⟩) (by omega)
  refine ⟨U,W,?_⟩
  apply List.append_cancel_right (bs:=I)
  apply List.append_cancel_left (as:=F)
  simpa only [←u,←w,List.append_assoc] using e.symm.trans eq

theorem GateLoc.hit (gate : GateLoc K b s)
    (pre : P <+: F++K) (src : P <+: M)
    (lim : F.length+s+10*b.length ≤ P.length) :
    GateLoc M b (F.length+s) := by
  obtain ⟨L,R,e,len⟩ := gate
  have left : F++L++ten b <+: F++K :=
    ⟨R,by rw [e];simp only [List.append_assoc]⟩
  obtain ⟨V,h⟩ := (List.prefix_of_prefix_length_le left pre
    (by simp only [List.length_append,ten,length_flatten_replicate];omega)).trans src
  exact ⟨F++L,V,h.symm,by rw [List.length_append,len]⟩

theorem periodic_gates (pos : 0<a.length) (cyc : CycContains a (ten b))
    (fr : FracPower a K) :
    ∃ s, s<a.length ∧ ∀ j : ℕ, s+j*a.length+10*b.length ≤ K.length →
      GateLoc K b (s+j*a.length) := by
  obtain ⟨i,d,pre⟩ := S44b.frac_prefix_rot pos fr
  obtain ⟨z,back⟩ := List.IsRotated.symm
    (show List.IsRotated a (a.rotate i) from ⟨i,rfl⟩)
  have mark : CycContains (a.rotate i) (ten b) :=
    cycContains_rotate (k:=z) (by rw [back];exact cyc)
  obtain ⟨A,B,C,eq,lo,_,_⟩ := double_cyclic
    (by rw [List.length_rotate];exact pos) mark
  refine ⟨A.length,by rwa [List.length_rotate] at lo,?_⟩
  intro j hi
  let R := a.rotate i
  let L := (List.replicate j R).flatten++A
  have l : L.length=A.length+j*a.length := by
    simp only [L,R,List.length_append,length_flatten_replicate,List.length_rotate];omega
  have e : L++ten b <+: (List.replicate (j+3) R).flatten := by
    unfold L R
    refine ⟨B++ten b++C,?_⟩
    rw [flatten_replicate_add,eq]
    simp only [List.append_assoc]
  have sub : L++ten b <+: K := S44b.prefix_pow_comparable e pre
    (by rw [List.length_append,l,ten,length_flatten_replicate];omega)
  obtain ⟨U,p⟩ := sub
  exact ⟨L,U,p.symm,l⟩

theorem no_gate_short (pos : 0<a.length) (cyc : CycContains a (ten b))
    (fr : FracPower a K) (none : ¬ten b <:+: K) : K.length < a.length+10*b.length := by
  obtain ⟨s,small,gates⟩ := periodic_gates pos cyc fr
  by_contra! big
  obtain ⟨L,R,eq,_⟩ := gates 0 (by omega)
  exact none ⟨L,R,eq.symm⟩

theorem no_gate_three (pos : 0<a.length) (cyc : CycContains a (ten b))
    (fr : FracPower a (D++X++Y))
    (left : ¬ten b <:+: D) (mid : ¬ten b <:+: X) (right : ¬ten b <:+: Y) :
    D.length+X.length+Y.length < 3*a.length+10*b.length := by
  obtain ⟨s,small,gates⟩ := periodic_gates pos cyc fr
  have le := cyc.length_le
  rw [ten,length_flatten_replicate] at le
  by_contra! big
  have one := gates 0 (by rw [List.length_append,List.length_append];omega)
  have two := gates 1 (by rw [List.length_append,List.length_append];omega)
  have three := gates 2 (by rw [List.length_append,List.length_append];omega)
  have dl : D.length < s+10*b.length := by
    by_contra! bad
    exact left (one.embed (show D++X++Y=[]++D++(X++Y) by simp) (by simp)
      (by rw [List.length_nil];omega))
  have yl : s+2*a.length < D.length+X.length := by
    by_contra! bad
    exact right (three.embed (show D++X++Y=(D++X)++Y++[] by simp)
      (by rw [List.length_append];omega) (by rw [List.length_append];omega))
  exact mid (two.embed rfl (by omega) (by omega))

theorem gate_iff_take (le : s+10*b.length ≤ K.length) :
    GateLoc K b s ↔ (K.drop s).take (10*b.length)=ten b := by
  constructor
  · rintro ⟨A,B,word,len⟩
    have size : (ten b).length=10*b.length := length_flatten_replicate _ _
    rw [word,←len,List.append_assoc,List.drop_left,← size,List.take_left]
  intro eq
  refine ⟨K.take s,(K.drop s).drop (10*b.length),?_,by rw [List.length_take];omega⟩
  rw [←eq,List.append_assoc,List.take_append_drop,List.take_append_drop]

theorem transfer_gate (fr : FracPower a K)
    (le : s+a.length+10*b.length≤K.length) :
    GateLoc K b s ↔ GateLoc K b (s+a.length) := by
  obtain ⟨j,L,R,e⟩ := fr
  have k := congrArg List.length e
  rw [List.length_append,List.length_append,length_flatten_replicate] at k
  have eq := block_window (z:=L.length+s) (d:=10*b.length)
    (show L++K++R=[]++(List.replicate j a).flatten++[] by simp [e]) (by omega)
  simp only [List.length_nil,Nat.zero_add,List.append_assoc,List.drop_length_add_append,
    Nat.add_assoc] at eq
  rw [List.drop_append_of_le_length (by omega),List.drop_append_of_le_length (by omega)] at eq
  rw [List.take_append_of_le_length (by rw [List.length_drop];omega),
    List.take_append_of_le_length (by rw [List.length_drop];omega)] at eq
  rw [gate_iff_take (by omega),gate_iff_take le,eq]

theorem clipped_free (hc : Selection.Root T k c)
    (fd : Sec72.Free (nextRoots T hn).set 10 D) (fy : Sec72.Free (nextRoots T hn).set 10 Y)
    (fr : FracPower a (D++X++Y)) (gx : FracPower c X)
    (size : 10*c.length ≤ X.length) (small : 10*c.length ≤ a.length) :
    D.length<a.length ∧ Y.length<a.length := by
  let K := D++X++Y
  constructor
  · by_contra! big
    obtain ⟨j,U,e⟩ := S44.rot_pow_prefix (k:=10) hc.prim.length_pos gx size
    have g : GateLoc K (c.rotate j) D.length :=
      ⟨D,U++Y,by unfold K;rw [←e];simp only [ten,List.append_assoc],rfl⟩
    have t := (transfer_gate (s:=D.length-a.length) (b:=c.rotate j) fr
      (by rw [List.length_append,List.length_append,List.length_rotate];omega)).mpr
      (by rwa [Nat.sub_add_cancel big])
    exact fd _ (hc.rotate hn le_rfl j) (t.embed (show D++X++Y=[]++D++(X++Y) by simp)
      (by simp) (by rw [List.length_nil,List.length_rotate];omega))
  by_contra! big
  obtain ⟨j,V,e⟩ := S44.rot_pow_prefix (k:=10) (hc.inverse le_rfl).prim.length_pos
    (fracPower_invRev gx) (by rw [FreeGroup.invRev_length,FreeGroup.invRev_length];omega)
  let b := invRev ((invRev c).rotate j)
  have hb : Selection.Root T k b := ((hc.inverse le_rfl).rotate hn le_rfl j).inverse le_rfl
  have n : b.length=c.length := by
    unfold b;rw [FreeGroup.invRev_length,List.length_rotate,FreeGroup.invRev_length]
  have x : X=invRev V++ten b := by
    have e' := congrArg invRev e
    rw [FreeGroup.invRev_append,FreeGroup.invRev_invRev,S41.invRev_pow] at e'
    exact e'.symm
  have g : GateLoc K b (D.length+V.length) := by
    refine ⟨D++invRev V,Y,?_,by rw [List.length_append,FreeGroup.invRev_length]⟩
    unfold K;rw [x];simp only [List.append_assoc]
  have len := congrArg List.length x
  rw [List.length_append,FreeGroup.invRev_length,ten,length_flatten_replicate] at len
  have t := (transfer_gate (s:=D.length+V.length) (b:=b) fr
    (by rw [List.length_append,List.length_append];omega)).mp g
  exact fy _ hb (t.embed (show D++X++Y=(D++X)++Y++[] by simp)
    (by rw [List.length_append];omega) (by rw [List.length_append];omega))

end Burnside253.Paths.Hub
end

-- Burnside253/QuietSlice
section
-- SPDX-License-Identifier: GPL-3.0-only

namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Track WindowTurn
open Burnside253.Step (withRoots)
open Decided (fixedWords)
open Descending (Chain entry live)
open FreeGroup (invRev)
variable {m n k N i j t u r q s e w : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {O : Config m} {p : ℕ → ℕ} {A : Chain}
    {X Y Z a b c h F I P Q U V W R D K L M H : Wd m}
    {g : Cube T (withRoots T) hn N p O}

theorem terminal_overlap (one : 1≤n) (hb : Selection.Root T k b)
    (hc : Selection.Root T k c) (run : FracPower c X)
    (gate : ten b <:+: X) (small : 10*b.length ≤ a.length)
    (tight : 9*c.length < 2*a.length) :
    b.length=c.length ∨ 81*b.length < 2*a.length := by
  have fr := Sec72.fracPower_infix run gate
  obtain ⟨i,r⟩ := (frac_iff hc.prim [] (ten b) []).mp fr
  obtain ⟨j,s⟩ := (frac_iff hb.prim [] (ten b) []).mp ⟨10,List.infix_refl _⟩
  have p : (nextRoots T one).family.current (lineOf b hb.prim j) := ⟨_,hb,j,rfl⟩
  have q : (nextRoots T one).family.current (lineOf c hc.prim i) := ⟨_,hc,i,rfl⟩
  by_cases e : lineOf b hb.prim j=lineOf c hc.prim i
  · exact .inl (congrArg Line.p e)
  have lm := (Geometry.overlap p q e (s.common r le_rfl le_rfl le_rfl le_rfl)).2.1
  rw [Nat.add_sub_cancel_left,ten,length_flatten_replicate] at lm
  change 10*b.length < b.length+c.length at lm
  right;omega

theorem terminal_loss
    (ha : NewFree T a) (hc : Selection.Root T k c) (hb : Selection.Root T k b)
    (cyc : CycContains a (ten b))
    (fr : FracPower a (D++X++Y))
    (fd : Sec72.Free (nextRoots T hn).set 10 D)
    (fy : Sec72.Free (nextRoots T hn).set 10 Y)
    (gx : FracPower c X) (price : 11*c.length<2*X.length) :
    9*c.length < 2*a.length ∧
    ((D.length+X.length+Y.length<3*a.length+10*b.length ∧ ¬ten b <:+: X) ∨
     (D.length+X.length+Y.length<3*a.length+c.length ∧ b.length=c.length) ∨
     (D.length+X.length+Y.length<3*a.length+c.length+20*b.length ∧ 81*b.length<2*a.length)) := by
  have sz := fresh_overlap hn hc ha gx (Sec72.fracPower_infix fr
    (List.infix_append_right.trans List.infix_append_left))
  have tight : 9*c.length<2*a.length := by omega
  have small := cyc.length_le
  rw [ten,length_flatten_replicate] at small
  have left := fd b hb
  have right := fy b hb
  refine ⟨tight,?_⟩
  by_cases gate : ten b <:+: X
  swap
  · exact .inl ⟨no_gate_three ha.1.length_pos cyc fr left gate right,gate⟩
  right
  rcases terminal_overlap hn hb hc gx gate small tight with eq|low
  · have length := gate.length_le
    rw [ten,length_flatten_replicate] at length
    obtain ⟨l,h⟩ := clipped_free hc fd fy fr gx (by omega) (by omega)
    exact .inl ⟨by omega,eq⟩
  have lf := no_gate_short ha.1.length_pos cyc (Sec72.fracPower_infix fr
    (List.infix_append_left.trans List.infix_append_left)) left
  have rf := no_gate_short ha.1.length_pos cyc (Sec72.fracPower_infix fr List.infix_append_right) right
  exact .inr ⟨by omega,low⟩

theorem terminal_cover
    (ha : NewFree T a) (hc : Selection.Root T k c) (hb : Selection.Root T k b)
    (cyc : CycContains a (ten b))
    (fr : FracPower a K) (long : 9*a.length≤K.length)
    (eq : F++K=P++D++X++Y)
    (fd : Sec72.Free (nextRoots T hn).set 10 D)
    (fy : Sec72.Free (nextRoots T hn).set 10 Y)
    (gx : FracPower c X) (ax : FracPower a X)
    (price : X=[] ∨ 11*c.length<2*X.length) :
    ∃ J, P=F++J ∧ K=J++D++X++Y := by
  have bound := cyc.length_le
  rw [ten,length_flatten_replicate] at bound
  have old := fresh_overlap hn hc ha gx ax
  have x : 9*X.length < 11*a.length := by
    rcases price with rfl|big
    · have := ha.1.length_pos;rw [List.length_nil];omega
    omega
  have yl : Y.length ≤ K.length := by
    by_contra! bad
    have sub : K <:+ Y := List.suffix_of_suffix_length_le
      (show K <:+ P++D++X++Y by rw [←eq];exact List.suffix_append _ _)
      (List.suffix_append _ _) bad.le
    have := no_gate_short ha.1.length_pos cyc fr
      (fun g => fy b hb (g.trans sub.isInfix))
    omega
  have y : Y <:+ K := List.suffix_of_suffix_length_le
    (show Y <:+ F++K by rw [eq];exact List.suffix_append _ _)
    (List.suffix_append _ _) yl
  have ys := no_gate_short ha.1.length_pos cyc (Sec72.fracPower_infix fr y.isInfix) (fy b hb)
  have total := congrArg List.length eq
  simp only [List.length_append] at total
  have lead : F.length≤P.length := by
    by_contra! bad
    have pre : F <+: P++D := List.prefix_of_prefix_length_le
      (show F <+: P++D++X++Y by rw [←eq];exact List.prefix_append _ _)
      ((List.prefix_append _ _).trans (List.prefix_append _ _)) (by rw [List.length_append];omega)
    obtain ⟨B,r⟩ := pre
    have sub : B <:+ D := by
      exact List.suffix_of_suffix_length_le (show B <:+ P++D by rw [← r];exact List.suffix_append _ _)
        (List.suffix_append _ _) (by
          have := congrArg List.length r
          simp only [List.length_append] at this;omega)
    have ke : K=B++X++Y := by
      apply List.append_cancel_left (as:=F)
      rw [eq,←r];simp only [List.append_assoc]
    have f := Sec72.fracPower_infix fr (show B <:+: K by
      rw [ke];exact List.infix_append_left.trans List.infix_append_left)
    have := no_gate_short ha.1.length_pos cyc f (fun g => fd b hb (g.trans sub.isInfix))
    rw [ke,List.length_append,List.length_append] at long
    omega
  obtain ⟨J,j⟩ := List.prefix_of_prefix_length_le
    (show F <+: P++D++X++Y by rw [←eq];exact List.prefix_append _ _)
    (((List.prefix_append P D).trans (List.prefix_append _ X)).trans (List.prefix_append _ Y)) lead
  refine ⟨J,j.symm,?_⟩
  apply List.append_cancel_left (as:=F)
  rw [eq,←j];simp only [List.append_assoc]

set_option maxHeartbeats 800000 in
theorem terminal_bound {J : Wd m}
    (ha : NewFree T a) (hc : Selection.Root T k c) (hb : Selection.Root T k b)
    (cyc : CycContains a (ten b))
    (fr : FracPower a K) (long : 9*a.length≤K.length)
    (split : K=J++D++X++Y)
    (fd : Sec72.Free (nextRoots T hn).set 10 D)
    (fy : Sec72.Free (nextRoots T hn).set 10 Y)
    (gx : FracPower c X) (price : X=[] ∨ 11*c.length<2*X.length)
    (low : s<a.length)
    (gates : ∀ j : ℕ, s+j*a.length+10*b.length ≤ K.length → GateLoc K b (s+j*a.length)) :
    s+3*a.length+10*b.length ≤ J.length ∧
    (J.length < s+5*a.length+10*b.length →
      X≠[] ∧ 9*c.length < 2*a.length ∧
      (s+4*a.length+10*b.length≤J.length ∨
        (a.length<X.length ∧ s+4*a.length+3*c.length<J.length)) ∧
      (27*(s+3*a.length+10*b.length)+28*a.length ≤ 27*J.length ∨
        (a.length<23*b.length ∧ s+4*a.length+5*b.length ≤ J.length))) := by
  have bl := cyc.length_le
  rw [ten,length_flatten_replicate] at bl
  have top := hb.prim.length_pos
  have now := gates 7 (by omega)
  have tail : s+7*a.length < J.length+D.length+X.length := by
    by_contra! bad
    have len := congrArg List.length split
    simp only [List.length_append] at len
    exact fy b hb (now.embed (show K=(J++D++X)++Y++[] by rw [split,List.append_nil])
      (by simp only [List.length_append];omega) (by simp only [List.length_append];omega))
  by_cases late : s+5*a.length+10*b.length ≤ J.length
  · exact ⟨by omega,fun no => (no.not_ge late).elim⟩
  have stop : J.length+D.length < s+6*a.length+10*b.length := by
    by_contra! bad
    exact fd b hb ((gates 6 (by omega)).embed
      (show K=J++D++(X++Y) by rw [split,List.append_assoc (J++D)]) (by omega) bad)
  have ne : X≠[] := by intro ex;rw [ex,List.length_nil] at tail;omega
  have fx := Sec72.fracPower_infix fr (show D++X++Y <:+: K by
    rw [split];simp only [List.append_assoc];exact List.infix_append_right)
  obtain ⟨cap,branches⟩ := terminal_loss ha hc hb cyc fx fd fy gx (price.resolve_left ne)
  have len := congrArg List.length split
  simp only [List.length_append] at len
  have avoid : ¬ten b <:+: X → s+4*a.length+10*b.length≤J.length := by
    intro free
    by_contra! bad
    have small : J.length+D.length < s+5*a.length+10*b.length := by
      by_contra! endp
      exact fd b hb ((gates 5 (by omega)).embed
        (show K=J++D++(X++Y) by rw [split,List.append_assoc (J++D)]) (by omega) endp)
    exact free ((gates 6 (by omega)).embed split (by rw [List.length_append];omega)
      (by rw [List.length_append];omega))
  have longX : J.length < s+4*a.length+10*b.length → a.length<X.length := by
    intro bad
    have small : J.length+D.length < s+5*a.length+10*b.length := by
      by_contra! endp
      exact fd b hb ((gates 5 (by omega)).embed
        (show K=J++D++(X++Y) by rw [split,List.append_assoc (J++D)]) (by omega) endp)
    omega
  rcases branches with ⟨sh,none⟩|⟨sh,eq⟩|⟨sh,sz⟩
  · have := avoid none
    exact ⟨by omega,fun _ => ⟨ne,cap,.inl this,by omega⟩⟩
  · by_cases fit : s+4*a.length+10*b.length≤J.length
    · exact ⟨by omega,fun _ => ⟨ne,cap,.inl fit,by omega⟩⟩
    have := longX (by omega)
    exact ⟨by omega,fun _ => ⟨ne,cap,.inr ⟨this,by omega⟩,by omega⟩⟩
  exact ⟨by omega,fun _ => ⟨ne,cap,by omega,by omega⟩⟩

end Burnside253.Paths.Hub
end

-- Burnside253/QuietReader
section
-- SPDX-License-Identifier: GPL-3.0-only




namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Track WindowTurn
open Burnside253.Step (withRoots)
open Decided (fixedWords)
open Descending (Chain entry live)
open FreeGroup (invRev)
variable {m n k N i j t u r q s e w : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {O : Config m} {p : ℕ → ℕ} {A : Chain}
    {X Y Z a b c h F I P Q U V W R D K L M H : Wd m}
    {g : Cube T (withRoots T) hn N p O}
variable {J : Wd m} {l : ℕ} {y : Line (Fin m × Bool)}

theorem GateLoc.read (gate : GateLoc K b s) (one : 1≤n)
    (hb : Selection.Root T k b) :
    ∃ z, (nextRoots T one).family.current z ∧ z.p=b.length ∧
      Reads K z s (s+10*b.length) := by
  obtain ⟨L,R,eq,len⟩ := gate
  obtain ⟨j,rd⟩ := (frac_iff hb.prim L (ten b) R).mp ⟨10,List.infix_refl _⟩
  rw [←eq,len,ten,length_flatten_replicate] at rd
  exact ⟨_,⟨_,hb,j,rfl⟩,rfl,rd⟩

theorem GateLoc.weigh (gate : GateLoc K b t) (hb : Selection.Root T k b)
    (pre : P <+: K) (src : P <+: M)
    (cur : (nextRoots T hn).family.current y) (rd : Reads M y l r)
    (left : l≤t) (right : t+5*b.length ≤ r) (endp : t+5*b.length ≤ P.length) :
    b.length ≤ y.p := by
  obtain ⟨z,cz,per,rz⟩ := gate.read hn hb
  have shared : SamePrefix K M P.length := by
    obtain ⟨L,e⟩ := pre
    obtain ⟨R,f⟩ := src
    intro i hi
    rw [←e,←f,List.getElem?_append_left hi,List.getElem?_append_left hi]
  have seen := (rz.restrict (a:=t) (b:=t+5*b.length) le_rfl (by omega) (by omega)).copy
    shared endp src.length_le
  by_cases same : y=z
  · exact le_of_eq (per.symm.trans (congrArg Line.p same.symm))
  have lm := (Geometry.overlap cur cz same
    (rd.common seen left le_rfl right le_rfl)).2.1
  omega

theorem quiet_mark
    (ha : NewFree T a) (old : Z ∈ T.Can k) (sub : ten a <:+: Z)
    (quiet : QuietPowers T a 37)
    (fa : FracPower a J) (pre : F++J <+: M)
    (space : 2*a.length ≤ J.length)
    (start : F.length+2*a.length < r)
    (stop : l < F.length+J.length)
    (mark : Marks.marked (nextRoots T hn).family M l r) :
    ∃ y, (nextRoots T hn).family.current y ∧ Reads M y l r ∧
      l+45*y.p ≤ r ∧ F.length < l ∧ F.length+J.length < r ∧
      F.length+J.length < l+2*a.length ∧ F.length+J.length < l+a.length+y.p ∧
      ∃ L U R, M=L++U++R ∧ L.length=l ∧ l+U.length=F.length+J.length ∧ FracPower a U := by
  obtain ⟨z,mk,el,er⟩ := mark
  have good := Marks.mem_iff.mp mk
  have wide := good.long
  have read := good.run.toReads
  obtain ⟨d,hd,j,he⟩ := good.current
  have root : Selection.Root T k d := hd
  rw [el,er,he] at read wide
  change l+45*d.length ≤ r at wide
  have rd : Reads M (lineOf d root.prim j) l r := read
  have order := rd.order
  obtain ⟨Q,w⟩ := pre
  obtain ⟨L,U,R,e,len,sx,inf⟩ := word_frame (i:=max l F.length)
    (j:=min r (F.length+J.length)) w.symm (by omega) (by omega) (by omega)
  have fx := Sec72.fracPower_infix fa inf
  have gx : FracPower d U := by
    apply (frac_iff root.prim L U R).mpr
    refine ⟨j,?_⟩
    rw [←e]
    exact rd.restrict (by omega) (by omega) (by omega)
  have rt := (Selection.root_iff hn).mpr root
  have twice := splice_overlap hn (D:=withRoots T) rfl ha.1 ha.2.2 old sub rt fx gx
  have once := fresh_overlap hn root ha gx fx
  have fine := quiet rt fx gx
  refine ⟨lineOf d root.prim j,⟨_,root,j,rfl⟩,rd,?_,?_,?_,?_,?_,L,U,R,e,?_,?_,fx⟩
  · change l+45*d.length ≤ r;omega
  · omega
  · omega
  · omega
  · change F.length+J.length < l+a.length+d.length;omega
  · omega
  · omega

theorem quiet_meet
    (cur : (nextRoots T hn).family.current y) (rd : Reads M y l r)
    (wide : l+45*y.p≤r)
    (left : l<P.length) (cross : P.length<r)
    (short : P.length<l+a.length+y.p)
    (price : a.length+c.length < 33*y.p)
    (root : Selection.Root T k c)
    (e : M=P++H++W++Q)
    (free : Sec72.Free (nextRoots T hn).set 10 H)
    (fr : FracPower (invRev c) W) (long : 11*c.length≤W.length)
    (word : M=L++U++R) (i : L.length=l) (j : l+U.length=P.length) :
    FracPower (invRev c) U := by
  have fit : Fits (nextRoots T hn).set 20 H := by
    intro d hd V inf fx
    have := Sec72.Free.bnd (nextRoots T hn).rotate hd free V inf fx
    omega
  have reach := WindowTurn.inside (P:=P) (Q:=W++Q) fit cur
    (show Reads (P++H++(W++Q)) y l r by rw [← List.append_assoc (P++H),←e];exact rd)
  have atW : P.length+H.length+y.p+c.length ≤ r := by omega
  have hc := root.inverse le_rfl
  obtain ⟨t,read⟩ := (frac_iff hc.prim (P++H) W Q).mp fr
  rw [←e,List.length_append] at read
  let z := lineOf (invRev c) hc.prim t
  have cz : (nextRoots T hn).family.current z := ⟨_,hc,t,rfl⟩
  have per : z.p=c.length := FreeGroup.invRev_length
  have same : z=y := by
    by_contra other
    obtain ⟨hi,lo,_⟩ := Geometry.overlap cz cur other
      (read.common (l:=P.length+H.length) (r:=min r (P.length+H.length+W.length))
        rd le_rfl (by omega) (by omega) (by omega))
    omega
  apply (frac_iff hc.prim L U R).mpr
  refine ⟨t,?_⟩
  rw [←word,i,j]
  change Reads M z l P.length
  rw [same]
  exact rd.restrict le_rfl left.le cross.le

end Burnside253.Paths.Hub
end

-- Burnside253/QuietBlocker
section
-- SPDX-License-Identifier: GPL-3.0-only

namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Track WindowTurn
open Burnside253.Step (withRoots)
open Decided (fixedWords)
open Descending (Chain entry live)
open FreeGroup (invRev)
variable {m n k N i j t u r q s e w : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {O : Config m} {p : ℕ → ℕ} {A : Chain}
    {X Y Z a b c h F I P Q U V W R D K L M H : Wd m}
    {g : Cube T (withRoots T) hn N p O}
variable {J : Wd m} {l : ℕ}

theorem quiet_opposite (hc : Selection.Root T k c)
    (small : 9*c.length<2*a.length)
    (fa : FracPower a X) (gx : FracPower c X) (price : 11*c.length<2*X.length)
    (fu : FracPower a U) (gu : FracPower (invRev c) U)
    (alt : a.length<U.length ∨ (a.length<X.length ∧ c.length<U.length)) :
    False := by
  rcases alt with past|⟨past,over⟩
  · have hx : FracPower (invRev (invRev c)) X := by rwa [FreeGroup.invRev_invRev]
    have hi := negative_blocks (hc.inverse le_rfl) (a:=a)
      (by rw [FreeGroup.invRev_length];omega) fa hx (by rw [FreeGroup.invRev_length];omega) fu gu
    omega
  have hi := negative_blocks hc (by omega) fu gu over fa gx
  omega

set_option maxHeartbeats 700000 in
theorem quiet_blocker
    (ha : NewFree T a) (old : Z ∈ T.Can k) (sub : ten a <:+: Z)
    (quiet : QuietPowers T a 37)
    (hb : Selection.Root T k b) (cyc : CycContains a (ten b))
    (small : 10*b.length≤a.length)
    (fr : FracPower a K) (long : 9*a.length≤K.length)
    (split : K=J++D++X++Y) (src : F++J <+: M)
    (fd : Sec72.Free (nextRoots T hn).set 10 D)
    (fy : Sec72.Free (nextRoots T hn).set 10 Y)
    (hc : Selection.Root T k c) (gx : FracPower c X) (ax : FracPower a X)
    (price : X=[] ∨ 11*c.length<2*X.length)
    (tail : X=[] ∨ ∃ H W Q, M=F++J++H++W++Q ∧
      Sec72.Free (nextRoots T hn).set 10 H ∧ FracPower (invRev c) W ∧ 11*c.length≤W.length)
    (low : s<a.length)
    (gates : ∀ j : ℕ, s+j*a.length+10*b.length ≤ K.length → GateLoc K b (s+j*a.length))
    (hit : eitherMark (nextRoots T hn) M (F++K++I) l r)
    (left : l<F.length+(s+3*a.length)+10*b.length)
    (right : F.length+(s+2*a.length)<r) :
    False := by
  obtain ⟨fit,bound⟩ := terminal_bound ha hc hb cyc fr long split fd fy gx price low gates
  rcases hit with mark|mark
  swap
  · obtain ⟨_,_,_,_,_,_,no,_⟩ := quiet_mark ha old sub quiet fr
      (List.prefix_append _ I) (by omega) (by omega) (by omega) mark
    omega
  have pre : J <+: K := ⟨D++X++Y,by rw [split];simp only [List.append_assoc]⟩
  have pre' : F++J <+: F++K := ⟨D++X++Y,by rw [split];simp only [List.append_assoc]⟩
  obtain ⟨y,cur,rd,wide,start,cross,twice,once,L,U,R,word,i,j,fu⟩ :=
    quiet_mark ha old sub quiet (Sec72.fracPower_infix fr pre.isInfix)
      src (by omega) (by omega) (by omega) mark
  obtain ⟨ne,tiny,alt,lim⟩ := bound (by omega)
  have pay : a.length+c.length < 33*y.p := by
    rcases lim with hi|⟨hi,last⟩
    · omega
    have gate := (gates 4 (by omega)).hit (F:=F)
      (List.prefix_refl (F++K)) (List.prefix_refl (F++K)) (by rw [List.length_append];omega)
    have := gate.weigh hb pre' src cur rd (by omega) (by omega) (by rw [List.length_append];omega)
    omega
  obtain ⟨H,W,Q,e,free,fw,size⟩ := tail.resolve_left ne
  have inv := quiet_meet cur rd wide (by rw [List.length_append];omega)
    (by rw [List.length_append];omega) (by rw [List.length_append];omega)
    pay hc e free fw size word i (by rw [List.length_append,j])
  exact quiet_opposite hc tiny ax gx (price.resolve_left ne) fu inv (by omega)

end Burnside253.Paths.Hub
end

-- Burnside253/QuietTerminal
section
-- SPDX-License-Identifier: GPL-3.0-only

namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Track WindowTurn
open Burnside253.Step (withRoots)
open Decided (fixedWords)
open Descending (Chain entry live)
open FreeGroup (invRev)
variable {m n k N i j t u r q s e w : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {O : Config m} {p : ℕ → ℕ} {A : Chain}
    {X Y Z a b c h F I P Q U V W R D K L M H : Wd m}
    {g : Cube T (withRoots T) hn N p O}
variable {J : Wd m}

theorem terminal_guard [Stable T]
    (mem : F++K++I ∈ fixedWords T)
    (ix : Index (nextRoots T hn) N p O) (h : Records g A)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (hb : Selection.Root T k b) (small : 10*b.length ≤ a.length)
    (src : F++J <+: O.w) (pre : F++J <+: F++K)
    (fit : s+3*a.length+10*b.length ≤ J.length)
    (gates : ∀ j : ℕ, s+j*a.length+10*b.length ≤ K.length → GateLoc K b (s+j*a.length))
    (clear : ∀ l r, eitherMark (nextRoots T hn) O.w (F++K++I) l r →
      l<F.length+(s+3*a.length)+10*b.length → F.length+(s+2*a.length)<r → False) :
    ReachesLeft (g.v (Incoming.solve A n)).w (F++K++I) F := by
  have px := pre.trans (List.prefix_append _ I)
  have size := pre.length_le
  rw [List.length_append,List.length_append] at size
  have pos := hb.prim.length_pos
  have long : F.length < (F++J).length := by rw [List.length_append];omega
  let x := Incoming.solve A n
  by_cases turned : ∃ i, On N i ∧ x i = true
  swap
  · have same : g.v x = g.v zero := by
      apply g.agree
      intro j hj
      cases bit : x j
      · rfl
      exact (turned ⟨j,hj,bit⟩).elim
    exact ⟨F++J,by rw [show Incoming.solve A n=x from rfl,same,g.start];exact src,px,long⟩
  obtain ⟨i,hi,bit,before⟩ := first_turn turned
  have st : F.length+(s+2*a.length) < (O.s i).start := by
    by_contra! early
    have on : i ∈ active N (Incoming.solve A n) := mem_active.mpr ⟨hi,bit⟩
    have pair := h.clear_left ix tg mem px src on early
    obtain ⟨y,cy,py,ry⟩ := ((gates 2 (by omega)).hit pre src
      (by rw [List.length_append];omega)).read hn hb
    obtain ⟨z,cz,pz,rz⟩ := ((gates 3 (by omega)).hit pre src
      (by rw [List.length_append];omega)).read hn hb
    obtain ⟨l,r,mark,lf,rt⟩ := pair y z _ (F.length+(s+3*a.length))
      cy cz le_rfl (by omega) (by rw [List.length_append];omega) (by rw [py];exact ry)
      (by rw [pz];exact rz)
    exact clear l r mark (by omega) rt
  obtain ⟨L,R,e,left⟩ := (gates 0 (by omega)).hit pre src (by rw [List.length_append];omega)
  obtain ⟨W,u,v,wide⟩ := g.near_protect hi bit before e hb
    (by rw [List.length_append,ten,length_flatten_replicate];omega)
  rcases le_total W.length (F++J).length with short|more
  · exact ⟨W,v,(List.prefix_of_prefix_length_le u src short).trans px,by omega⟩
  exact ⟨F++J,(List.prefix_of_prefix_length_le src u more).trans v,px,long⟩

set_option maxHeartbeats 700000 in
theorem quiet_terminal [Stable T] [Splice6 T] (lb : 191 ≤ n) (odd : n%2=1)
    (sel : Selection.UpTo T k) (pos : 0<k)
    (ha : NewFree T a) (fixed : Z ∈ fixedWords T) (sub : ten a <:+: Z)
    (quiet : QuietPowers T a 37) (fr : FracPower a K) (long : 9*a.length ≤ K.length)
    (mem : F++K++I ∈ fixedWords T) (band : Flexible T (by omega) M)
    (po : P <+: M) (loss : F++K=P++D++X++Y)
    (fd : Sec72.Free (nextRoots T (by omega)).set 10 D)
    (fy : Sec72.Free (nextRoots T (by omega)).set 10 Y)
    (root : Selection.Root T k c) (run : FracPower c X) (ax : FracPower a X)
    (price : X=[] ∨ 11*c.length < 2*X.length)
    (tail : X=[] ∨ ∃ H W Q, M=P++H++W++Q ∧
      Sec72.Free (nextRoots T (by omega)).set 10 H ∧
      FracPower (invRev c) W ∧ 11*c.length ≤ W.length) :
    ReachesLeft (Decided.rule227 lb T M) (F++K++I) F := by
  have old := (TailChart.fixed_strip (by omega) fixed).1
  obtain ⟨b,hb,cyc,small⟩ := ha.hidden_root (by omega) old sub
  obtain ⟨J,e,split⟩ := terminal_cover ha root hb cyc fr long loss fd fy run ax price
  rw [e] at po tail
  have pre : F++J <+: F++K := ⟨D++X++Y,by rw [split];simp only [List.append_assoc]⟩
  obtain ⟨s,low,gates⟩ := periodic_gates ha.1.length_pos cyc fr
  have fit := (terminal_bound ha root hb cyc fr long split fd fy run price low gates).1
  obtain ⟨N,p,O,A,g₀,ix,eq,h,tg,_⟩ := flex_front (by omega) band
  have comp := Computed.make g₀ ix h tg
  have code := ((Decided.band227 lb odd sel pos).mp comp).2
  rw [eq] at code
  rw [code]
  apply terminal_guard mem ix h tg hb small (by rw [eq];exact po) pre fit gates
  intro l r mark left right
  rw [eq] at mark
  exact quiet_blocker ha old sub quiet hb cyc small fr long split po fd fy root run ax price
    tail low gates mark left right

end Burnside253.Paths.Hub
end
