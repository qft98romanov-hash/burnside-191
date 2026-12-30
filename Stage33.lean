module
public import Stage07
public import Stage09
public import Stage13
public import Stage16
public import Stage17
public import Stage18
public import Stage19
public import Stage20
public import Stage21
public import Stage22
public import Stage23
public import Stage24
public import Stage28

@[expose] public section

-- Burnside253/ShortGate49
section
-- SPDX-License-Identifier: GPL-3.0-only




/-! An untouched six-fold gate after the ten-fold separator
is sufficient to recover a column of the local table. -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows Geometry
open FreeGroup (invRev)
open Descending (State SetB)
open Square (Span Bar)
variable {m n k N N' i j d r : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {D D' : RankData m} {hn : 1 ≤ n} {p p' : ℕ → ℕ}
    {A B P Q U U' b c : Wd m} {I J K H : Span}

namespace Track
open Cube (patch)
variable {O O' Y : Config m}
local notation "cv" => T.toTower.cls k

namespace Cube
variable (g : Cube T D hn N p O) (f : Cube T D' hn N' p' O')

open Hub
variable [Splice6 T]
theorem barrier_six_single (hi : On N i) (hi' : On N' i)
    (e : O.w = P++ten b++Q++(List.replicate 6 c).flatten++U) (e' : O'.w = P++ten b++Q++(List.replicate 6 c).flatten++U')
    (hb : Selection.Root T k b) (hc : Selection.Root T k c)
    (before : (O.s i).stop ≤ P.length) (span : O.s i = O'.s i)
    (phase : O.phase p i = O'.phase p' i) (pr : cv (O.pre i) = cv (O'.pre i))
    (s : Bool) :
    (g.v (patch i false s false)).s i = (f.v (patch i false s false)).s i ∧
    g.leftAt i s false = f.leftAt i s false := by
  let x := patch i false s false
  obtain ⟨V,out,lo⟩ := g.single_barrier hi (Q:=Q++(List.replicate 6 c).flatten++U)
    (by simp only [e,List.append_assoc]) hb before s
  obtain ⟨W,out',lo'⟩ := f.single_barrier hi' (Q:=Q++(List.replicate 6 c).flatten++U')
    (by simp only [e',List.append_assoc]) hb (span ▸ before) s
  have op : (g.v x).w = V++Q++(List.replicate 6 c).flatten++U := by simpa only [List.append_assoc] using out
  have oq : (f.v x).w = W++Q++(List.replicate 6 c).flatten++U' := by simpa only [List.append_assoc] using out'
  have a := g.single_jump hi s
  have b' := f.single_jump hi' s
  change cv (g.v x).w = _ at a
  change cv (f.v x).w = _ at b'
  rw [op,e,phase,pr] at a
  rw [oq,e'] at b'
  rw [Tower.cls_append,T.toTower.cls_append k (P++ten b++Q++(List.replicate 6 c).flatten),← mul_assoc] at a b'
  have z := (mul_right_cancel a).trans (mul_right_cancel b').symm
  rw [Tower.cls_append,T.toTower.cls_append k (W++Q)] at z
  have can := (g.valid x).can
  have can' := (f.valid x).can
  rw [op] at can
  rw [oq] at can'
  have gate : Pair.Gate (T.Can k) ((List.replicate 6 c).flatten) := by
    intro L R P Q h j
    obtain ⟨Z,old,sub⟩ := hc.long
    have ten_sub : ten c <:+: Z :=
      (TowerFull.pow_prefix_le (a:=c) (show 10 ≤ 10*n by omega)).isInfix.trans sub
    exact Splice6.get (T:=T) (L:=L) (R:=R) (P:=P) (Q:=Q)
      hc.prim hc.red hc.fresh old ten_sub h j
  obtain rfl := List.append_cancel_right (gate.left_eq (T:=T.toTower)
    le_rfl can can' (mul_right_cancel z))
  have equal : (g.v x).w.take V.length = (f.v x).w.take V.length := by
    rw [op,oq];simp only [List.append_assoc,List.take_left]
  have link := g.link f (x:=x) (y:=x) hi hi' phase rfl (z:=1)
    (by rw [one_mul,pr])
  have clean : ∀ t, On N t → t < i → x t = false :=
    fun t _ lt => by simp [x,patch,lt.ne]
  rw [g.corr_initial hi clean,f.corr_initial hi' (fun t _ lt => by simp [x,patch,lt.ne]),
    mul_one,inv_one,mul_one] at link
  have per : p i = p' i := by rw [← g.phase_length hi,← f.phase_length hi',phase]
  have other := (f.valid x).bar _ hi'
  rw [← per] at other
  obtain ⟨d,l,r,l',r',_⟩ := link.prefix (g.valid x).can (f.valid x).can ((g.valid x).bar _ hi) other
  have bars := Transport.same_bar ((g.valid x).bar _ hi) other (s:=0) (s':=0)
    (t:=V.length) (t':=V.length) (d:=d)
    (by omega) lo.le (by omega) lo'.le
    (by simpa only [Transport.part,List.drop_zero,Nat.sub_zero] using equal)
    (by omega) (by omega) (by omega) (by omega)
  have eq : (g.v x).s i = (f.v x).s i := by
    simp [Transport.atCut] at bars
    exact Span.eq bars.1 bars.2
  have preEq : (g.v x).pre i = (f.v x).pre i := by
    have le : ((g.v x).s i).start ≤ V.length := by
      change ((g.v x).s i).stop < V.length at lo
      unfold Span.stop at lo;omega
    rw [Config.pre,Config.pre,← eq]
    simpa only [List.take_take,Nat.min_eq_left le] using
      congrArg (List.take ((g.v x).s i).start) equal
  have val := congrArg cv preEq
  unfold x at val
  rw [g.single_pre hi,f.single_pre hi',← phase,← pr] at val
  exact ⟨eq,Priority.walk_injective T (g.phase_root hi) (mul_left_cancel val)⟩


/-- Common column at zero and equal priority even if a right neighbour
passes through one of the separators. -/
private theorem barrier_six_core (hi : On N i) (hi' : On N' i)
    (e : O.w = P++ten b++Q++(List.replicate 6 c).flatten++U) (e' : O'.w = P++ten b++Q++(List.replicate 6 c).flatten++U')
    (hb : Selection.Root T k b) (hc : Selection.Root T k c)
    (before : (O.s i).stop ≤ P.length)
    (marks : ∀ j, 0 < j → j ≤ i → O.s j = O'.s j ∧ p j = p' j)
    (code : Wd m → ℕ) :
    (∀ l s, g.w (patch i l s false) i = f.w (patch i l s false) i) ∧
    g.priority code i = f.priority code i ∧
    (∀ l s r, g.w (patch i l s r) i = f.w (patch i l s r) i →
      (g.mark (patch i l s r) i 85 ↔ f.mark (patch i l s r) i 85)) := by
  have ord := (g.valid zero).toOrdered
  rw [g.start] at ord
  have data (j : ℕ) (hj : 0 < j) (le : j ≤ i) :
      O.phase p j = O'.phase p' j ∧ cv (O.pre j) = cv (O'.pre j) := by
    obtain ⟨span,per⟩ := marks j hj le
    have on : On N j := ⟨hj,le.trans hi.2⟩
    have stop : (O.s j).stop ≤ P.length := by
      rcases le.lt_or_eq with lt|rfl
      · exact (((ord.bar _ on).order (ord.bar _ hi) (ord.lt _ _ on hi lt)).le.trans before)
      · exact before
    unfold Span.stop at stop
    have large := (ord.bar _ on).1
    have atHead : (O.s j).start+p j ≤ P.length := by omega
    have left : (O.s j).start ≤ P.length := by omega
    constructor
    · simp only [Config.phase,e,e',← span,← per,List.take_drop,List.append_assoc,
        List.take_append_of_le_length atHead]
    · simp only [Config.pre,e,e',← span,List.append_assoc,List.take_append_of_le_length left]
  obtain ⟨span,per⟩ := marks i hi.1 le_rfl
  obtain ⟨phase,pr⟩ := data i hi.1 le_rfl
  have single := g.barrier_six_single f hi hi' e e' hb hc before span phase pr
  have head (s : Bool) : g.w (patch i false s false) i = f.w (patch i false s false) i :=
    congrArg Span.width (single s).1
  have same (s : Bool) : g.leftAt i s = f.leftAt i s := by
    funext l
    by_cases pos : 1 < i
    · have left : On N (i-1) := ⟨by omega,(Nat.sub_le i _).trans hi.2⟩
      have left' : On N' (i-1) := ⟨by omega,(Nat.sub_le i _).trans hi'.2⟩
      obtain ⟨ph,pre⟩ := data (i-1) left.1 (Nat.sub_le i _)
      have eq := g.consecutive f (x:=patch i l s false) (y:=patch i l s false) (z:=1)
        left (by rw [Nat.sub_add_cancel hi.1];exact hi) left'
        (by rw [Nat.sub_add_cancel hi'.1];exact hi') ph
      rw [Nat.sub_add_cancel hi.1] at eq
      exact eq phase rfl rfl (by rw [one_mul,pre]) (by rw [one_mul,pr])
    have a := g.leftAt_diff hi s false true
    have b₀ := f.leftAt_diff hi' s false true
    unfold w at a b₀
    rw [g.flatL (by unfold On;omega)] at a
    rw [f.flatL (by unfold On;omega)] at b₀
    have := (single s).2
    cases l <;> cases s <;> simp only [Bool.false_eq_true,↓reduceIte] at * <;> omega
  refine ⟨?_,?_,?_⟩
  · intro l s
    have x := g.leftAt_diff hi s l false
    have y := f.leftAt_diff hi' s l false
    rw [same,head] at x
    cases s <;> simp only [Bool.false_eq_true,↓reduceIte] at x y <;> omega
  · funext L R
    unfold priority center
    rw [per,phase,same false,same true]
  intro l s r wd
  have eq : (g.v (patch i l s r)).phase p i = (f.v (patch i l s r)).phase p' i := by
    rw [g.vertex_phase hi,f.vertex_phase hi',g.coord_actual hi,f.coord_actual hi',phase,same]
  have bg := (g.valid (patch i l s r)).bar _ hi
  have bf := (f.valid (patch i l s r)).bar _ hi'
  unfold Config.phase at eq
  unfold Cube.mark
  rw [per] at bg eq ⊢
  exact ⟨fun h => h.of_phase bf eq wd,fun h => h.of_phase bg eq.symm wd.symm⟩

theorem barrier_six_tag_column (hi : On N i) (hi' : On N' i)
    (e : O.w = P++ten b++Q++(List.replicate 6 c).flatten++U) (e' : O'.w = P++ten b++Q++(List.replicate 6 c).flatten++U')
    (hb : Selection.Root T k b) (hc : Selection.Root T k c)
    (before : (O.s i).stop ≤ P.length)
    (marks : ∀ j, 0 < j → j ≤ i → O.s j = O'.s j ∧ p j = p' j)
    (code : Wd m → ℕ) :
    (∀ l s, g.w (patch i l s false) i = f.w (patch i l s false) i) ∧
    g.priority code i = f.priority code i ∧
    (∀ l s, g.mark (patch i l s false) i 85 ↔ f.mark (patch i l s false) i 85) := by
  obtain ⟨col,tie,tags⟩ := g.barrier_six_core f hi hi' e e' hb hc before marks code
  exact ⟨col,tie,fun l s => tags l s false (col l s)⟩

end Cube
end Track
end Burnside253.Paths
end

-- Burnside253/NextExposed
section
-- SPDX-License-Identifier: GPL-3.0-only








/-! Between two neighboring sites with at least one missing site, every hidden
mark forces the interaction to vanish. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Descending (State Chain next silent entry site)
open Square (Bar Span)
variable {m n k i j t N M : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {Y O : Config m} {p q : ℕ → ℕ} {hn : 1 ≤ n} {x a b : State} {B : Chain}
    {g : Cube T D hn N p O} {f : Cube T D hn M q Y}

namespace Contact
variable (c : Contact g f x)
include c

theorem no_hidden_edge [Hub.Stable T] (iy : Index (nextRoots T hn) M q Y) (eqp : q t = q (t+1)) (ix : Index (nextRoots T hn) N p O) (hf : Records f B) (ht : On M t) (hj : On M (t+1))
    (_anyMiss : Missing N M (g.v x) Y t ∨ Missing N M (g.v x) Y (t+1))
    (hi : On N i)
    (l : (Y.s t).start < ((g.v x).s i).start)
    (r : ((g.v x).s i).start < (Y.s (t+1)).start) :
    silent B t true ∧ silent B (t+1) false := by
  classical
  let b : State := fun v => decide ((v = t ∨ v = t+1) ∧
    ∃ i, MatchSites N M (g.v x) Y i v ∧ x i=true)
  have support (v) (_ : On M v) (hit : b v=true) :
      ∃ i, MatchSites N M (g.v x) Y i v := by
    obtain ⟨_,i,m,_⟩ := of_decide_eq_true hit
    exact ⟨i,m⟩
  obtain ⟨a,bits⟩ := MatchBits.of_right f.pin_start support
  have fix (v) (pick : v = t ∨ v = t+1) (i) (hit : MatchSites N M (g.v x) Y i v) :
      x i=b v := by
    rw [Bool.eq_iff_iff]
    simp only [b,decide_eq_true_eq]
    refine ⟨fun yes => ⟨pick,i,hit,yes⟩, ?_⟩
    rintro ⟨_,u,h,e⟩
    rw [hit.left_unique h (g.valid x).toOrdered,e]
  have pos := ht.1
  have long : f.mark b t 30 := by
    apply Marked.of_long ((f.valid b).bar _ ht)
    have cap := (rich_iff_mark.mp (f.rich_unmoved iy (x:=Function.update b (t+1) false) ht
      (by simp [b,show t-1 ≠ t by omega,show t-1 ≠ t+1 by omega]) (by simp))).width
    have loss := (f.equal_loss ht hj (.inl rfl) eqp b).1
    unfold Cube.w at loss
    cases hit : b (t+1)
    · rw [←hit,Function.update_eq_self] at cap
      omega
    rw [←hit,Function.update_eq_self] at loss
    omega
  have long' : f.mark b (t+1) 30 := by
    apply Marked.of_long ((f.valid b).bar _ hj)
    have cap := (rich_iff_mark.mp (f.rich_unmoved iy (x:=Function.update b t false) hj
      (by simp) (by simp [Function.update_of_ne (by omega : t+1+1 ≠ t),b,show t+1+1 ≠ t by omega]))).width
    have loss := (f.equal_loss hj ht (.inr rfl) eqp.symm b).1
    unfold Cube.w at loss
    cases hit : b t
    · rw [←hit,Function.update_eq_self] at cap
      omega
    rw [←hit,Function.update_eq_self] at loss
    omega
  exact c.no_hidden Hub.Stable.mix ix hf bits ht hj long long' (c.room_at bits ht (fix _ (.inl rfl)))
    (c.room_at bits hj (fix _ (.inr rfl)))
    (fix _ (.inl rfl)) (fix _ (.inr rfl)) hi ((c.reverse_start_iff bits hi ht).mp l)
    ((c.start_iff bits hi hj).mp r)

theorem no_exposed [Hub.Stable T] (ix : Index (nextRoots T hn) N p O) (_iy : Index (nextRoots T hn) M q Y)
    (hf : Records f B) (ht : On M (j-1)) (_hv : On M (j+1))
    (left : ¬silent B (j-1) true) (right : ¬silent B j true)
    (miss : Missing N M (g.v x) Y j)
    (lb : 191 ≤ n)
    (mean :
      (∃ r, ((n:ℤ)-44)*((entry B j).p:ℤ) < (entry B j).F false false r + (entry B j).F true false r) ∨
      (∃ l, ((n:ℤ)-44)*((entry B j).p:ℤ) < (entry B j).F l false false + (entry B j).F l false true))
    (all : ∀ l b, (entry B j).F l false b ≤ 46*((entry B j).p:ℤ) →
      (∀ y z, (Incoming.paySite B j true).F y false z < (Incoming.paySite B j true).F y true z) → False) : False := by
  have rev (t : ℕ) (hj : Descending.live B t) (hj' : Descending.live B (t+1)) :
      silent B (t+1) false ↔ silent B t true := by
    simp only [silent,next,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte,
      Nat.add_sub_cancel,hj,hj',not_true_eq_false,false_or]
    exact and_comm
  have use := rev (j-1) (hf.isOn.mpr ht) (by rw [Nat.sub_add_cancel miss.1.1];exact hf.isOn.mpr miss.1)
  rw [Nat.sub_add_cancel miss.1.1] at use
  obtain ⟨low,tag⟩ := c.short_both Hub.Stable.mix ix hf miss (fun sound => left (use.mp sound)) right
  rcases low with ⟨l,r,small⟩|cap
  · exact all _ _ small (fun a r => hf.paid_low hf.force_valid (hf.isOn.mpr miss.1) lb (tag a r))
  have bound := mul_le_mul_of_nonneg_right (show (191:ℤ) ≤ n by omega)
    (Int.natCast_nonneg (entry B j).p)
  rcases mean with ⟨r,h⟩|⟨l,h⟩
  · rw [sub_mul] at h
    have := cap false r
    have := cap true r
    omega
  rw [sub_mul] at h
  have := cap l false
  have := cap l true
  omega
end Contact
#print axioms Contact.no_exposed
end Burnside253.Paths.Track
end

-- Burnside253/NextNeighbor
section
-- SPDX-License-Identifier: GPL-3.0-only




/-! Comparing a short source with a fixed prefix. When the following period
is large relative to the source, two doors fit inside the visible bar and
erase any shorter following mark on the fixed side. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Square (Bar Span)
open Descending (Chain entry live site flat)
open Burnside253.Step (withRoots)
variable {m n k N M u j i d : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {L U Q : Wd m} {O O' : Config m} {p q : ℕ → ℕ}

namespace Index
private theorem index_bar {F : Roots (Fin m × Bool)} {i : ℕ}
    (ix : Index F N p O) (hi : On N i) :
    Bar F O.w (p i) (O.s i) := by
  obtain ⟨u,h,s,d⟩ := ix.label hi
  rw [s,d]
  exact Square.marked_bar h


variable (ix : Index (nextRoots T hn) N p O) (iy : Index (nextRoots T hn) M q O')
    (ex : O.w = L++U) (ey : O'.w = L++Q)
include ix

include ex ey
/-- Copy the visible part of the last mark with its left blocker,
then extend on exactly the same line in the second word. -/
theorem viewer_bar27 (hi : On N u)
    (left : (O.s u).start+25*p u ≤ L.length) :
    ∃ I, Bar (nextRoots T hn) O'.w (p u) I ∧ I.start = (O.s u).start ∧
      min L.length (O.s u).stop ≤ I.stop := by
  have width := ix.width_lower hi
  have same : SamePrefix O.w O'.w L.length := by
    intro i h
    rw [ex,ey,
      List.getElem?_append_left h,List.getElem?_append_left h]
  have len : L.length ≤ O'.w.length := by
    rw [ey,List.length_append]
    omega
  obtain ⟨_,x,hx,per,run⟩ := index_bar ix hi
  have vis := (run.restrict (a:=(O.s u).start) (b:=min L.length (O.s u).stop)
    le_rfl (by unfold Span.stop;omega) (min_le_right ..)).copy same (min_le_left ..) len
  obtain ⟨e,le,rr⟩ := extend_right vis (by
    intro i hi
    rw [←same i (by omega)]
    exact run.left i hi)
  have stop : (⟨(O.s u).start,e-(O.s u).start⟩ : Span).stop = e :=
    Nat.add_sub_of_le rr.order
  refine ⟨⟨(O.s u).start,e-(O.s u).start⟩,Bar.of_long ?_ hx per ?_,rfl,by rw [stop];exact le⟩
  · change 11*p u ≤ e-(O.s u).start
    unfold Span.stop at le
    omega
  rw [stop]
  exact rr


end Index
variable {A B : Chain}
    {g : Cube T (withRoots T) hn N p O} {f : Cube T (withRoots T) hn M q O'}

namespace Records
private theorem short_doors {X : Wd m} {I : Square.Span}
    (bar : Square.Bar (nextRoots T hn) X d I) (lg : 23*d ≤ I.width) :
    ∃ H c e R : Wd m, Selection.Root T k c ∧ Selection.Root T k e ∧
      X = H++ten c++[]++ten e++R ∧ H.length = I.start+3*d ∧
      (H++ten c++[]++ten e).length = I.start+23*d := by
  obtain ⟨H,c,U,hc,lc,lh,s⟩ := Bridge.block (d:=3*d) (e:=0) bar (by omega)
  obtain ⟨K,e,R,he,le,lk,z⟩ := Bridge.block (d:=13*d) (e:=0) bar (by omega)
  have a : H++ten c <+: X := ⟨U,s.symm⟩
  have b : K <+: X := ⟨ten e++R,by rw [← List.append_assoc];exact z.symm⟩
  have eq : H++ten c = K := by
    rw [List.prefix_iff_eq_take.mp a,List.prefix_iff_eq_take.mp b]
    congr 1
    rw [List.length_append,ten,length_flatten_replicate,lc]
    omega
  rw [← eq] at z
  refine ⟨H,c,e,R,hc,he,by rw [List.append_nil];exact z,lh,?_⟩
  rw [List.append_nil,eq,List.length_append,ten,length_flatten_replicate,le]
  omega

theorem zero_column (g : Cube T (withRoots T) hn N p O) (hf : Records f B)
    (ix : Index (nextRoots T hn) N p O) (iy : Index (nextRoots T hn) M q O')
    [Forward ix L.length] [Forward iy L.length]
    (ex : O.w = L++U) (ey : O'.w = L++Q)
    (hi : On N i) (hi' : On M i) (hu : On N (i+1))
    (big : p i < p (i+1)) (room : (O.s (i+1)).start + 25*p (i+1) ≤ L.length) :
    (entry B i).p < (entry B (i+1)).p ∨
      ∀ l b, (entry B i).F l b false = (entry B i).F l b true := by
  have z := hf.isOn.mpr hi'
  by_cases hv : On M (i+1)
  swap
  · right
    intro l b
    rw [hf.reading i z, hf.reading i z, Cube.w,Cube.w,f.flatR hv]
  have after := hf.isOn.mpr hv
  by_cases lg : q i < q (i+1)
  · left
    rwa [hf.period _ z,hf.period _ after]
  right
  have early := ix.viewer_earlier hu hi (by omega)
  obtain ⟨_,same,pq⟩ := ix.prefix_site iy ex ey hi (by omega)
  obtain ⟨I,bar,start,vis⟩ := ix.viewer_bar27 ex ey hu room
  have len : 25*p (i+1) ≤ I.width := by
    have := ix.width_lower hu
    unfold Span.stop at vis
    omega
  have sum {X : Wd m} {a b} {I J : Span}
      (x : Bar (nextRoots T hn) X a I) (y : Bar (nextRoots T hn) X b J)
      (lt : I.start < J.start) : I.stop < J.start + a + b := by
    have ord := x.order y lt
    obtain ⟨_,l,cl,rfl,rl⟩ := x
    obtain ⟨_,r,cr,rfl,rr⟩ := y
    exact (rl.ordered_overlap rr cl cr lt ord).2.2.1
  have sep : I.stop < (O'.s (i+1)).start+p (i+1)+q (i+1) := by
    have other := f.pin_start.bar _ hv
    rcases lt_trichotomy I.start (O'.s (i+1)).start with lt|eq|gt
    · exact sum bar other lt
    · have := (bar.inject other eq).2
      omega
    have v := (other.contact bar gt).2
    unfold Span.contact at v
    have shared := (iy.prefix_site ix ey ex hv (by omega)).2.1
    rw [shared,start] at gt
    exact (lt_irrefl _ gt).elim
  have le := sum (g.pin_start.bar _ hi) (g.pin_start.bar _ hu) (ix.strict hi hu (by omega)).1
  obtain ⟨H,c,e,R,hc,he,s,lh,le'⟩ := short_doors bar (by omega)
  intro l b
  rw [hf.reading i z,hf.reading i z,
    f.barrier_flat hi' s hc he (by rw [←same];omega)
      (fun _ => by unfold Span.stop at sep;omega)]

theorem neighbor_cost (h : Records g A) (hf : Records f B)
    (ix : Index (nextRoots T hn) N p O) (iy : Index (nextRoots T hn) M q O')
    [Forward ix L.length] [Forward iy L.length]
    (ex : O.w = L++U) (ey : O'.w = L++Q)
    (hi : On N i) (hi' : On M i) (hj : On N j) (lt : i < j)
    (room : (O.s j).start + 25*p j ≤ L.length) :
    (entry B i).p < (entry B (i+1)).p ∨
      (∀ l b, (entry B i).F l b false = (entry B i).F l b true) ∨
      p (i+1) ≤ p i := by
  have a := h.isOn.mpr hi
  have u : On N (i+1) := ⟨by omega,lt.trans_le hj.2⟩
  by_cases big : p i < p (i+1)
  · have reach : (O.s (i+1)).start + 25*p (i+1) ≤ L.length := by
      rcases (show i+1 ≤ j by omega).eq_or_lt with eq|lt'
      · exact eq ▸ room
      have early := ix.viewer_earlier hj u lt'
      have := ix.width_lower u
      unfold Span.stop at early
      omega
    exact (zero_column g hf ix iy ex ey hi hi' u big reach).imp_right Or.inl
  exact .inr (.inr (le_of_not_gt big))

end Records
end Burnside253.Paths.Track
end

-- Burnside253/NextSeam201
section
-- SPDX-License-Identifier: GPL-3.0-only




/-! Two distinct bars of equal period cannot each occupy more than
twenty-one periods of a seam consisting of two free pieces and a
single central fragment.  The central fragment need not be maximal. -/
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Bar Span)
variable {m q : ℕ} {D : Roots (Fin m × Bool)} {U M V A G B : Wd m} {I J : Span}

def SplitCenter (D : Roots (Fin m × Bool)) (M : Wd m) : Prop :=
  ∃ A G B, M=A++G++B ∧ Fits D.set 20 A ∧ Fits D.set 20 B ∧
    (Fits D.set 20 G ∨ ∃ a, a ∈ D.set ∧ FracPower a G)

private theorem touches (fa : Fits D.set 20 A) (fb : Fits D.set 20 B)
    {x : Line (Fin m × Bool)} (cx : D.family.current x) (px : x.p=q)
    (rx : Run (U++(A++G++B)++V) x I.start I.stop)
    (use : max I.start U.length + 21*q < min I.stop (U.length+(A++G++B).length)) :
    max I.start (U.length+A.length) + q < min I.stop (U.length+A.length+G.length) ∧
    (I.stop ≤ U.length+A.length+G.length ∨ U.length+A.length ≤ I.start →
      max I.start (U.length+A.length) + 11*q < min I.stop (U.length+A.length+G.length)) := by
  have fst := inside (P:=U) (Q:=G++B++V) fa cx
    (show Reads (U++A++(G++B++V)) x I.start I.stop from
      by simpa only [List.append_assoc] using rx.toReads)
  have snd := inside (P:=U++A++G) (Q:=V) fb cx
    (show Reads (U++A++G++B++V) x I.start I.stop from
      by simpa only [List.append_assoc] using rx.toReads)
  simp only [List.length_append] at fst snd use
  omega

theorem SplitCenter.not_pair (seam : SplitCenter D M)
    (first : Bar D (U++M++V) q I) (last : Bar D (U++M++V) q J)
    (lt : I.start < J.start) (gt : I.stop < J.stop)
    (use : max I.start U.length + 21*q < min I.stop (U.length+M.length))
    (use' : max J.start U.length + 21*q < min J.stop (U.length+M.length)) : False := by
  obtain ⟨A,G,B,rfl,fa,fb,fg⟩ := seam
  obtain ⟨_,x,cx,px,rx⟩ := first
  obtain ⟨_,z,cz,pz,rz⟩ := last
  have ov := (rx.ordered_overlap rz cx cz lt gt).2.2.2 (by omega)
  obtain ⟨l,f⟩ := touches (I:=I) fa fb cx px rx use
  obtain ⟨r,g⟩ := touches (I:=J) fa fb cz pz rz use'
  specialize f (.inl (by omega))
  specialize g (.inr (by omega))
  rcases fg with fg|⟨a,ha,frac⟩
  · have := inside (P:=U++A) (Q:=B++V) fg cx
      (show Reads (U++A++G++(B++V)) x I.start I.stop from
        by simpa only [List.append_assoc] using rx.toReads)
    rw [List.length_append] at this
    omega
  obtain ⟨t,rd⟩ := (frac_iff (D.primitive _ ha) (U++A) G (B++V)).mp frac
  let y := lineOf a (D.primitive _ ha) t
  have cy : D.family.current y := ⟨a,ha,t,rfl⟩
  have ry : Reads (U++(A++G++B)++V) y (U.length+A.length) (U.length+A.length+G.length) := by
    simpa only [List.append_assoc,List.length_append] using rd
  have xy : x=y := by
    by_contra ne
    have agr := rx.common ry (le_max_left ..) (le_max_right ..) (min_le_left ..) (min_le_right ..)
    have := (Geometry.overlap cx cy ne agr).1
    omega
  subst x
  exact rx.right (ry.at_pos I.stop (by omega) (by omega))

theorem SplitCenter.not_pair32 (seam : SplitCenter D M)
    (first : Bar D (U++M++V) q I) (last : Bar D (U++M++V) q J)
    (lt : I.start < J.start) (gt : I.stop < J.stop)
    (wide : 53*q < I.width) (wide' : 53*q < J.width)
    (low : U.length < I.start+32*q) (high : J.stop < U.length+M.length+32*q) :
    False := by
  obtain ⟨_,x,cx,px,rx⟩ := id first
  obtain ⟨_,z,cz,pz,rz⟩ := id last
  have ov := (rx.ordered_overlap rz cx cz lt gt).2.2.2 (by omega)
  exact seam.not_pair first last lt gt (by unfold Span.stop at *;omega)
    (by unfold Span.stop at *;omega)

end Burnside253.Paths.WindowTurn

namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
variable {m n k : ℕ} {D : Roots (Fin m × Bool)} {L A G B R M : Wd m}

/-- The middle cannot contain the central thirty periods of a
clean 85-period interval of a maximal current reading. -/
def ClearCross (D : Roots (Fin m × Bool)) (L M R : Wd m) : Prop :=
  ∀ (x : Line (Fin m × Bool)) (s t a : ℕ), D.family.current x →
    Run (L++M++R) x s t → s ≤ a → a+85*x.p ≤ t → x.clean a →
    L.length < a+29*x.p → a+59*x.p < L.length+M.length → False

def ClearSpans (D : Roots (Fin m × Bool)) (P Q X : Wd m) : Prop :=
  ∃ L M R, X=L++M++R ∧ L <+: P ∧ R <:+ Q ∧ ClearCross D L M R

def CheapInput (T : TowerFull m n 10 0 (k : ℕ∞)) (one : 1 ≤ n)
    (X Z Y : Wd m) : Prop :=
  205 ≤ n ∨ ClearSpans (nextRoots T one) X Z Y

theorem ClearCross.of_fit (f : Fits D.set 60 M) : ClearCross D L M R := by
  intro x s t a cx rx l r _ lo hi
  have := inside f cx rx.toReads
  have hp := x.pos
  omega

/-- When a clean 85-period interval crosses the seam, its middle
ten periods lie in the central fragment, independently of its root. -/
theorem center_ten (fa : Fits D.set 20 A) (fb : Fits D.set 20 B)
    {x : Line (Fin m × Bool)} {s t a : ℕ} (cx : D.family.current x)
    (rx : Run (L++(A++G++B)++R) x s t) (l : s ≤ a) (r : a+85*x.p ≤ t)
    (lo : L.length < a+29*x.p) (hi : a+59*x.p < L.length+(A++G++B).length) :
    L.length+A.length < a+39*x.p ∧ a+49*x.p < L.length+A.length+G.length := by
  have fst := inside (P:=L) (Q:=G++B++R) fa cx
    (show Reads (L++A++(G++B++R)) x s t from
      by simpa only [List.append_assoc] using rx.toReads)
  have snd := inside (P:=L++A++G) (Q:=R) fb cx
    (show Reads (L++A++G++B++R) x s t from
      by simpa only [List.append_assoc] using rx.toReads)
  simp only [List.length_append] at fst snd hi
  have hp := x.pos
  omega

theorem WideSeamAt.clear (h : WideSeamAt 76 D L M R) : ClearCross D L M R := by
  obtain ⟨A,G,B,rfl,fa,fb,y,u,v,cy,ry,p,q,_,len⟩ := h
  intro x s t a cx rx l r clean lo hi
  obtain ⟨g,h⟩ := center_ten fa fb cx rx l r lo hi
  have agree := rx.common ry.toReads (l:=a+39*x.p) (r:=a+49*x.p)
    (by omega) (by omega) (by omega) (by omega)
  have xy : x=y := by
    by_contra ne
    exact agree.no_clean_left cx cy ne le_rfl (by omega) ((x.clean_mul a 39).mpr clean)
  subst y
  have := x.pos
  have := rx.coincide ry (by omega) (by omega)
  omega

end Burnside253.Paths.WindowTurn
end

-- Burnside253/NextShort
section
-- SPDX-License-Identifier: GPL-3.0-only













/-! Short active images. For a single active site only the zero
column is needed on the fixed side. Two separators beyond its end
supply this column, even when their source site is absent from
the other index. -/
namespace Burnside253.Incoming
open Descending Adaptive
open Paths (zero)
variable {n : ℤ} {A B : Chain} {i : ℕ}

/-- An unmarked output uses more than n−112 periods at the source. -/
theorem short_source (v : Valid A n) (hi : live A i) {x : State}
    (bit : x i = true) (peak : ∀ a b, (entry A i).F a (x i) b < 86*(entry A i).p) :
    (n-112)*(entry A i).p < Sweep.len A zero i := by
  have up := peak false false
  have sum := ((v.table _ hi true).sum false false false).1
  simp only [Sweep.len,zero,site,Site.H,Bool.not_false,↓reduceIte,bit] at up sum ⊢
  rw [sub_mul]
  omega

/-- At a fixed word the minimizing row can still use the zero
column, and the minimizing column costs less than 12 from there.
It suffices that the alternative row agree in the zero column. -/
theorem long_of_column (v : Valid A n) (w : Valid B n) (lb : 191 ≤ n)
    (fixed : ZeroTest B n) (hi : live A i) (hj : live B i)
    (per : (entry A i).p = (entry B i).p)
    (col : ∀ l, (entry A i).F l true false = (entry B i).F l true false)
    {C : Prop} (cost : (entry B i).p < (entry B (i+1)).p ∨
      (∀ l b, (entry B i).F l b false = (entry B i).F l b true) ∨
      C)
    {x : State} (bit : x i = true)
    (wins : ∀ l, (paySite B i true).F l true false < (paySite B i true).F l false false) :
    C ∧ 58*(entry A i).p < (entry A i).F (x (i-1)) true false ∧
      ∃ l, 72*(entry A i).p < (entry A i).F l true false := by
  obtain ⟨l,b,best⟩ := w.best hj
  have z : Usable B n i true false := by
    have a := w.actual i true
    rw [show solve B n (next i true) = false by rw [zero_iff.mpr fixed];rfl] at a
    exact a
  have sum := ((w.table _ hj true).sum l false b).1
  have low := (w.rectangle hj (.inr best.left) z best).2.1 true
  have near := w.cheap hj (.inr best.right) z l true
  rw [zero_iff.mpr fixed] at low
  have tab := v.table _ hi true
  have left := tab.row l (x (i-1)) true false
  have size := mul_le_mul_of_nonneg_right lb (Int.natCast_nonneg (entry A i).p)
  simp only [Sweep.len,zero,site,Site.H,Bool.not_false,↓reduceIte,bit,← per]
    at sum low near left ⊢
  rw [← col] at low near
  have paid := (w.pay_rectangle hj (.inr best.left) z best).2.1 true
  rw [zero_iff.mpr fixed] at paid
  simp only [zero] at paid
  have top := wins l
  rcases cost with lg|flat|cheap
  · have eq : b = false := by
      have allow' := best.right
      rw [allow,zero_iff.mpr fixed] at allow'
      simpa [next,lg,zero] using allow'
    rw [eq] at paid
    exact (top.not_ge paid).elim
  · have eq : (paySite B i true).F l false b = (paySite B i true).F l false false := by
      cases b
      · rfl
      symm
      by_cases safe : eligible B i
      · rw [pay_as safe,pay_as safe]
        exact (safe true l false false true).2.2 (flat _ _) (flat _ _)
      rw [pay_plain safe]
      exact flat _ _
    rw [eq] at paid
    exact (top.not_ge paid).elim
  exact ⟨cheap,by omega,l,by omega⟩

end Burnside253.Incoming


namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows Geometry Hub WindowTurn
open Descending (Chain entry live State)
open Decided (fixedWords)
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k N i j d : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {O : Config m} {p : ℕ → ℕ} {g : Cube T (withRoots T) hn N p O}
    {A : Chain} {L U M V X Y : Wd m} {x : State}

namespace Records
private theorem doors {z : ℕ} {I : Square.Span}
    (bar : Square.Bar (nextRoots T hn) X d I) (lg : z+20*d ≤ I.width) :
    ∃ H c e R : Wd m, Selection.Root T k c ∧ Selection.Root T k e ∧ e.length = d ∧
      X = H++ten c++[]++ten e++R ∧ H.length = I.start+z ∧
      (H++ten c++[]++ten e).length = I.start+z+20*d := by
  obtain ⟨H,c,U,hc,lc,lh,s⟩ := Bridge.block (d:=z) (e:=0) bar (by omega)
  obtain ⟨K,e,R,he,le,lk,z⟩ := Bridge.block (d:=z+10*d) (e:=0) bar (by omega)
  have a : H++ten c <+: X := ⟨U,s.symm⟩
  have b : K <+: X := ⟨ten e++R,by rw [← List.append_assoc];exact z.symm⟩
  have eq : H++ten c = K := by
    rw [List.prefix_iff_eq_take.mp a,List.prefix_iff_eq_take.mp b]
    congr 1
    rw [List.length_append,ten,length_flatten_replicate,lc]
    omega
  rw [← eq] at z
  refine ⟨H,c,e,R,hc,he,le,by rw [List.append_nil];exact z,lh,?_⟩
  rw [List.append_nil,eq,List.length_append,ten,length_flatten_replicate,le]
  omega

variable (h : Records g A) (ix : Index (nextRoots T hn) N p O)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
include h

theorem short_input (hi : On N i) (bit : x i = true)
    (small : ¬g.Carried x i) :
    n*p i < (O.s i).width + 112*p i := by
  have li := h.isOn.mpr hi
  have row (l r : Bool) : (entry A i).F l (x i) r < 86*(entry A i).p := by
    rw [h.reading _ li,h.period _ li]
    suffices g.w (Cube.patch i l (x i) r) i < 86*p i by exact_mod_cast this
    by_contra! big
    have yes := (h.tags _ li l (x i) r).mpr (Marked.of_long ((g.valid _).bar _ hi) big)
    rw [h.untagged_carried hi small] at yes
    contradiction
  have lt := Incoming.short_source h.force_valid li bit row
  rw [h.period _ li,h.length_at li,g.start,sub_mul] at lt
  omega

include ix
/-- The state can be arbitrary here. Neither the short site nor
the later site has to occur with its full image in another chart. -/
theorem long_before_at [Burnside253.Paths.Hub.Stable T] [Forward ix U.length] {z : ℕ} (lb : 191 ≤ n) (mem : X ∈ fixedWords T)
    (u : U <+: O.w) (u' : U <+: X) (hi : On N i) (hj : On N j) (lt : i < j)
    (before : (O.s i).stop ≤ (O.s j).start+z)
    (step : 10*p j ≤ z) (fits : z+20*p j ≤ (O.s j).width)
    (room : (O.s j).start+z+16*p j ≤ U.length)
    (gate : (O.s j).start+z+20*p j ≤ U.length ∨ Splice6 T) (bit : x i = true) :
    g.Carried x i := by
  obtain ⟨N',q,Y,B,f,iy,word,hf,_,front,fixed⟩ := front_fixed hn mem
  letI := front U.length
  obtain ⟨P,left⟩ := u
  obtain ⟨Q,right⟩ := u'
  have ey := (right.trans word.symm).symm
  have early := ix.viewer_earlier hj hi lt
  have pos := (g.pin_start.bar _ hj).pos
  have mks := ix.prefix_sites iy left.symm ey hi (by omega)
  obtain ⟨hi',_,per⟩ := mks i hi le_rfl
  obtain ⟨H,b,e,R,hb,he,ep,s,lh,le⟩ := doors (g.pin_start.bar _ hj) fits
  have both : (∀ l b, g.w (Cube.patch i l b false) i = f.w (Cube.patch i l b false) i) ∧
      (∀ l b, g.mark (Cube.patch i l b false) i 85 ↔ f.mark (Cube.patch i l b false) i 85) := by
    rcases gate with enough|six
    · have share : H++ten b++[]++ten e <+: U := List.prefix_of_prefix_length_le
        (show H++ten b++[]++ten e <+: O.w from ⟨R,s.symm⟩) ⟨P,left⟩ (by omega)
      obtain ⟨R',r⟩ := share.trans (show U <+: Y.w from ⟨_,ey.symm⟩)
      obtain ⟨cols,_,tags⟩ := g.barrier_tag_column f hi hi' s r.symm hb he (by omega)
        (fun a lo le => (mks a ⟨lo,le.trans hi.2⟩ le).2) listCode
      exact ⟨cols,tags⟩
    letI : Splice6 T := six
    have div : ten e = (List.replicate 6 e).flatten ++ (List.replicate 4 e).flatten :=
      flatten_replicate_add 6 4 e
    rw [div,← List.append_assoc,List.append_assoc (H++ten b++[]++_)] at s
    rw [div,← List.append_assoc,List.length_append,length_flatten_replicate,ep] at le
    have share : H++ten b++[]++(List.replicate 6 e).flatten <+: U :=
      List.prefix_of_prefix_length_le
        (show H++ten b++[]++(List.replicate 6 e).flatten <+: O.w from ⟨_,s.symm⟩) ⟨P,left⟩ (by omega)
    obtain ⟨R',r⟩ := share.trans (show U <+: Y.w from ⟨_,ey.symm⟩)
    obtain ⟨cols,_,tags⟩ := g.barrier_six_tag_column f hi hi' s r.symm hb he (by omega)
      (fun a lo le => (mks a ⟨lo,le.trans hi.2⟩ le).2) listCode
    exact ⟨cols,tags⟩
  obtain ⟨cols,tags⟩ := both
  have a := h.isOn.mpr hi
  have liveB := hf.isOn.mpr hi'
  by_contra missing
  obtain ⟨cheap,large,l,peak⟩ := Incoming.long_of_column h.force_valid hf.force_valid
    (by exact_mod_cast lb) fixed a liveB (by rw [h.period _ a,hf.period _ liveB,per])
    (fun l => by rw [h.reading _ a,hf.reading _ liveB,cols])
    (h.neighbor_cost hf ix iy left.symm ey hi hi' hj lt (by omega)) bit (by
      intro l
      apply hf.paid_low hf.force_valid liveB lb (l:=l) (s:=true) (b:=false)
      rw [Bool.eq_false_iff,Ne,hf.tags _ liveB,←tags,←h.tags _ a]
      have low := h.untagged_carried hi (x:=x) missing l false
      rw [bit] at low
      rw [low]
      decide)
  rw [h.period _ a,h.reading _ a] at large peak
  have mark : g.mark (Function.update x (i+1) false) i 57 := by
    apply Marked.of_long ((g.valid (Function.update x (i+1) false)).bar _ hi)
    change 58*p i ≤ g.w (Function.update x (i+1) false) i
    rw [g.reduce hi]
    simp only [Function.update_self,Function.update_of_ne (show i ≠ i+1 by omega),
      Function.update_of_ne (show i-1 ≠ i+1 by omega),bit]
    exact_mod_cast large.le
  apply missing
  intro _
  have next : On N (i+1) := ⟨by omega,lt.trans_le hj.2⟩
  have edge := g.pair next x
  have old := (g.valid (Function.update x (i+1) false)).toOrdered
  have now := (g.valid (Function.update x (i+1) true)).toOrdered
  have move : g.mark (Function.update x (i+1) false) i 57 →
      g.mark (Function.update x (i+1) true) i 46 :=
    (Marked.slide_near_front cheap edge.side g.rules.selected (old.bar _ hi) (now.bar _ hi)
        (old.lt _ _ hi next (by omega)) (now.lt _ _ hi next (by omega))
        (edge.left _ hi (by omega)) (by decide : 45 ≤ 46) (by unfold cost;split <;> omega)).1
  have base : g.mark (Function.update x (i+1) (x (i+1))) i 46 := by
    cases x (i+1)
    · exact Marked.weaken (d:=11) mark
    exact move mark
  rw [Function.update_eq_self] at base
  right
  refine ⟨Marked.weaken (d:=1) base,l,false,?_⟩
  rw [bit]
  exact_mod_cast peak


theorem long_before [Burnside253.Paths.Hub.Stable T] [Forward ix U.length] (lb : 191 ≤ n) (mem : X ∈ fixedWords T)
    (u : U <+: O.w) (u' : U <+: X) (hi : On N i) (hj : On N j) (lt : i < j)
    (room : (O.s j).start+31*p j ≤ U.length) (bit : x i = true) :
    g.Carried x i := by
  have early := ix.viewer_earlier hj hi lt
  have size := ix.width_lower hj
  exact h.long_before_at ix (z:=11*p j) lb mem u u' hi hj lt early.le (by omega)
    (by omega) (by omega) (.inl (by omega)) bit

omit h ix in
private theorem inv_mem [Burnside253.Paths.Hub.Stable T] (lb : 144 ≤ n) (mem : X ∈ fixedWords T) :
    invRev X ∈ fixedWords T := by
  have c : Computed T X X := mem
  have strip := (c.input lb).inv
  obtain ⟨Y,b⟩ := (Computed.domain lb).mpr strip
  have eq := c.reflection b rfl
  rw [eq] at b
  exact b

omit h in
/-- Right-hand form of the preceding estimate. -/
theorem long_after_at [Burnside253.Paths.Hub.Stable T] [back : Backward ix V.length] {z : ℕ} (lb : 191 ≤ n) (mem : Y ∈ fixedWords T)
    (v : V <:+ O.w) (v' : V <:+ Y) (hi : On N i) (hj : On N j) (lt : j < i)
    (before : (O.s j).stop ≤ (O.s i).start+z)
    (step : 10*p j ≤ z) (fits : z+20*p j ≤ (O.s j).width)
    (room : O.w.length-(O.s j).stop+z+16*p j ≤ V.length)
    (gate : O.w.length-(O.s j).stop+z+20*p j ≤ V.length ∨ Splice6 T) (bit : x i = true) :
    g.Carried x i := by
  obtain ⟨q,Z,B,f,base,iy,hf,_⟩ := g.reversed_chart ix (by omega)
  letI : Forward iy (invRev V).length := by
    rw [FreeGroup.invRev_length]
    exact back.mirror base iy
  let y : State := fun a => x (N+1-a)
  have bits (a) (on : On N a) : y (N+1-a) = x a := by
    unfold y
    rw [show N+1-(N+1-a)=a by have := on.2;omega]
  have out := g.reflect_from f base bits
  have pre : invRev V <+: Z.w := by rw [base.word];exact prefix_invRev_of_suffix v
  have len := hf.long_before_at iy (z:=z) lb (inv_mem (by omega) mem) pre
    (prefix_invRev_of_suffix v') hi.reverse hj.reverse (by have := hi.2;omega)
    (by
      have bound := (g.pin_start.bar _ hj).bound
      rw [base.stop hi (g.pin_start.bar _ hi).bound, base.start hj]
      omega)
    (by rw [base.period j hj];exact step)
    (by rw [base.period j hj,base.width hj];exact fits)
    (by rw [base.start hj,base.period j hj,FreeGroup.invRev_length];exact room)
    (by rw [base.start hj,base.period j hj,FreeGroup.invRev_length];exact gate)
    ((bits i hi).trans bit)
  intro no
  have old := len (fun l r hit => no r l (by rw [bits i hi] at hit;exact ((g.reflected_at f base hi).tags r (x i) l).mpr hit))
  rcases old with full|⟨mk,l,r,wide⟩
  · left
    unfold Cube.mark at full ⊢
    rw [out.word,out.span i hi,out.period i hi] at full
    exact Marked.unmirror ((g.valid x).bar _ hi) (by decide) full
  right
  refine ⟨?_,r,l,?_⟩
  · unfold Cube.mark at mk ⊢
    rw [out.word,out.span i hi,out.period i hi] at mk
    exact Marked.unmirror ((g.valid x).bar _ hi) (by decide) mk
  rw [base.period i hi,bits i hi] at wide
  rw [(g.reflected_at f base hi).widths]
  exact wide

omit h in
theorem long_after [Burnside253.Paths.Hub.Stable T] [back : Backward ix V.length] (lb : 191 ≤ n) (mem : Y ∈ fixedWords T)
    (v : V <:+ O.w) (v' : V <:+ Y) (hi : On N i) (hj : On N j) (lt : j < i)
    (room : O.w.length-(O.s j).stop+31*p j ≤ V.length) (bit : x i = true) :
    g.Carried x i := by
  have contact := ((g.pin_start.bar _ hj).contact (g.pin_start.bar _ hi) (ix.strict hj hi lt).1).1
  have size := ix.width_lower hj
  unfold Square.Span.contact at contact
  exact long_after_at (g:=g) ix (z:=11*p j) lb mem v v' hi hj lt (by omega) (by omega)
    (by omega) (by omega) (.inl (by omega)) bit

end Records

open scoped Classical in
noncomputable def Cube.shortSites (g : Cube T (withRoots T) hn N p O) (x : State) : Finset ℕ :=
  (active N x).filter fun i => ¬g.Carried x i

theorem Cube.mem_shortSites : i ∈ g.shortSites x ↔
    (On N i ∧ x i = true) ∧ ¬g.Carried x i := by
  simp [Cube.shortSites]

namespace Cube
variable (g : Cube T (withRoots T) hn N p O)
    (ix : Index (nextRoots T hn) N p O) (lb : 205 ≤ n)
    (ha : X ∈ fixedWords T) (hb : Y ∈ fixedWords T)
    (pre : U <+: X) (suf : V <:+ Y) (e : O.w = U++M++V)
    (seam : Seam (nextRoots T hn) U M V)

include ix lb ha hb pre suf e
/-- Every index strictly between two short active sites has too
little room on both fixed sides, hence touches the seam. -/
theorem short_between [Burnside253.Paths.Hub.Stable T] [Forward ix U.length] [back : Backward ix V.length] {t : ℕ} (hi : i ∈ g.shortSites x) (hj : j ∈ g.shortSites x)
    (lo : i < t) (up : t < j) :
    U.length < (O.s t).start+31*p t ∧
    (O.s t).stop < U.length+M.length+31*p t ∧ Meets U M (O.s t) := by
  obtain ⟨⟨oi,bi⟩,si⟩ := mem_shortSites.mp hi
  obtain ⟨⟨oj,bj⟩,sj⟩ := mem_shortSites.mp hj
  obtain ⟨_,h,_⟩ := g.frames ix (g.priority listCode)
  have on : On N t := ⟨oi.1.trans lo,up.le.trans oj.2⟩
  have l : U.length < (O.s t).start+31*p t := by
    by_contra! room
    have sub : U <+: O.w := ⟨M++V,by rw [e,List.append_assoc]⟩
    exact si (h.long_before ix (by omega) ha sub pre oi on lo room bi)
  have r : (O.s t).stop < U.length+M.length+31*p t := by
    have room : V.length < O.w.length - (O.s t).stop + 31*p t := by
      by_contra! no
      exact sj (Records.long_after (g:=g) ix (by omega) hb ⟨U++M,e.symm⟩ suf oj on up no bj)
    rw [e,List.length_append,List.length_append] at room
    have bound := (g.pin_start.bar t on).bound
    rw [e,List.length_append,List.length_append] at bound
    omega
  refine ⟨l,r,?_⟩
  have := ix.width_lower on
  unfold Meets Square.Span.stop
  unfold Square.Span.stop at r
  omega



include seam
/-- Every intermediate site has width strictly less than 93 periods.
Indeed an interval of width 93 would use over 31 periods of the seam
and so be the unique exceptional interval, itself below 93. -/
theorem short_middle [Burnside253.Paths.Hub.Stable T] [Forward ix U.length] [back : Backward ix V.length] {t : ℕ} (hi : i ∈ g.shortSites x) (hj : j ∈ g.shortSites x)
    (lo : i < t) (up : t < j) : (O.s t).width < 93*p t := by
  obtain ⟨l,r,_⟩ := g.short_between ix lb ha hb pre suf e hi hj lo up
  have on : On N t := ⟨(mem_shortSites.mp hi).1.1.1.trans lo,
      up.le.trans (mem_shortSites.mp hj).1.1.2⟩
  have bar := g.pin_start.bar t on
  rw [e] at bar
  obtain ⟨_,_,recog⟩ := seam.recognize
  by_contra! bad
  have long : max (O.s t).start U.length + 31*p t <
      min (O.s t).stop (U.length+M.length) := by
    have := bar.pos
    unfold Square.Span.stop at r ⊢
    omega
  exact bad.not_gt (recog bar long).2.2

theorem no_three_short [Burnside253.Paths.Hub.Stable T] [Forward ix U.length] [back : Backward ix V.length] {t : ℕ} (hi : i ∈ g.shortSites x) (ht : t ∈ g.shortSites x)
    (hj : j ∈ g.shortSites x) (lo : i < t) (up : t < j) : False := by
  have small := g.short_middle ix lb ha hb pre suf e seam hi hj lo up
  obtain ⟨_,h,_⟩ := g.frames ix (g.priority listCode)
  obtain ⟨⟨on,bit⟩,short⟩ := mem_shortSites.mp ht
  have large := h.short_input on bit short
  have := Nat.mul_le_mul_right (p t) lb
  omega

theorem short_span [Burnside253.Paths.Hub.Stable T] [Forward ix U.length] [back : Backward ix V.length] (hi : i ∈ g.shortSites x) (hj : j ∈ g.shortSites x) : j ≤ i+4 := by
  by_contra! far
  have u := (mem_shortSites.mp hi).1.1.1
  have v := (mem_shortSites.mp hj).1.1.2
  have a := (g.short_between ix lb ha hb pre suf e hi hj
    (show i < i+1 by omega) (by omega)).2.2
  have b := (g.short_between ix lb ha hb pre suf e hi hj
    (show i < i+4 by omega) (by omega)).2.2
  have := seam.three ix e ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ a b
  omega

/-- Uniform in the state, including intermediate vertices of the
cube. -/
theorem short_count [Burnside253.Paths.Hub.Stable T] [Forward ix U.length] [back : Backward ix V.length] (x : State) : (g.shortSites x).card ≤ 2 := by
  let s := g.shortSites x
  by_cases ne : s.Nonempty
  · let a := s.min' ne
    let b := s.max' ne
    have sa : a ∈ s := s.min'_mem ne
    have sb : b ∈ s := s.max'_mem ne
    have sub : s ⊆ {a,b} := by
      intro t ht
      have lo : a ≤ t := s.min'_le t ht
      have up : t ≤ b := s.le_max' t ht
      rcases lo.eq_or_lt with rfl|lo
      · simp
      rcases up.eq_or_lt with rfl|up
      · simp
      exact (g.no_three_short ix lb ha hb pre suf e seam sa ht sb lo up).elim
    exact (Finset.card_le_card sub).trans ((Finset.card_insert_le a {b}).trans (by simp))
  change s.card ≤ 2
  rw [Finset.not_nonempty_iff_eq_empty.mp ne]
  decide

end Cube
namespace Cube
variable (g : Cube T (withRoots T) hn N p O)
    (ix : Index (nextRoots T hn) N p O)
    (lb : 191 ≤ n)
    (ha : X ∈ fixedWords T) (hb : Y ∈ fixedWords T)

include ix lb

/-- If a turned image is missing, the input has a clean interval of
85 periods. This preserves phase information at both ends. -/
theorem short_input_mark (hi : i ∈ g.shortSites x) :
    Marked (nextRoots T hn) O.w (p i) (O.s i) 85 := by
  obtain ⟨⟨on,bit⟩,no⟩ := mem_shortSites.mp hi
  obtain ⟨_,h,_⟩ := g.frames ix (g.priority listCode)
  have off := h.untagged_carried on (x:=x) no false false
  rw [bit] at off
  rcases complementary_marks (hn:=hn) (j:=85) (g.pin_step on).side g.rules.selected
      (by omega) with mark|mark
  · exact mark
  have yes := (h.tags i (h.isOn.mpr on) false true false).mpr mark
  rw [off] at yes
  contradiction

include ha hb

/-- The left pair fits in thirty periods, the right in twenty-six
periods measured from a *clean* endpoint. Their complement has
more than thirty periods on the seam. -/
theorem no_three203 [Burnside253.Paths.Hub.Stable T] [Forward ix U.length] [back : Backward ix V.length] [Splice6 T] (pre : U <+: X) (suf : V <:+ Y) (e : O.w = U++M++V)
    (seam : ClearCross (nextRoots T hn) U M V)
    {t : ℕ} (hi : i ∈ g.shortSites x) (ht : t ∈ g.shortSites x)
    (hj : j ∈ g.shortSites x) (lo : i < t) (up : t < j) : False := by
  obtain ⟨⟨oi,bi⟩,si⟩ := mem_shortSites.mp hi
  obtain ⟨⟨oj,bj⟩,sj⟩ := mem_shortSites.mp hj
  obtain ⟨_,h,_⟩ := g.frames ix (g.priority listCode)
  have ot := (mem_shortSites.mp ht).1.1
  obtain ⟨z,cz,pz,rz,a,l,r,c⟩ := g.short_input_mark ix lb ht
  have bar := g.pin_start.bar _ ot
  have bound := bar.bound
  have pos := bar.pos
  obtain ⟨_,u,cu,_,ru⟩ := g.pin_start.bar _ oi
  obtain ⟨_,v,cv,_,rv⟩ := g.pin_start.bar _ oj
  have good : Marks.Good _ _ ⟨z,(O.s t).start,(O.s t).stop⟩ :=
    ⟨cz,rz,a,l,by change a+45*z.p ≤ (O.s t).stop;omega,c⟩
  obtain ⟨ll,le⟩ := ix.strict oi ot lo
  obtain ⟨rl,re⟩ := ix.strict ot oj up
  have before : (O.s i).stop < a+10*z.p := good.before cu ru ll le l c
  have after : a+40*z.p+35*z.p < (O.s j).start :=
    good.after cv rv rl re (by change a+40*z.p+45*z.p ≤ (O.s t).stop;omega) ((z.clean_mul a 40).mpr c)
  have smallL : U.length < a+29*p t := by
    by_contra! room
    have sub : U <+: O.w := ⟨M++V,by rw [e,List.append_assoc]⟩
    apply si
    apply h.long_before_at ix (z:=a+10*p t-(O.s t).start) lb ha sub pre oi ot lo
      (by omega) (by omega) _ (by omega) (.inr ‹Splice6 T›) bi
    unfold Square.Span.stop at r
    omega
  have smallR : a+59*p t < U.length+M.length := by
    by_contra! room
    rw [e,List.length_append,List.length_append] at bound
    apply sj
    apply Records.long_after_at (g:=g) ix (z:=(O.s t).stop-(a+75*p t))
      lb hb ⟨U++M,e.symm⟩ suf oj ot up (by omega) (by omega) _
      (by rw [e,List.length_append,List.length_append];omega) (.inr ‹Splice6 T›) bj
    unfold Square.Span.stop at r ⊢
    omega
  rw [e] at rz
  exact seam z _ _ a cz rz l (by omega) c (by omega) (by omega)

end Cube
end Burnside253.Paths.Track

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows Geometry Hub WindowTurn
open Descending (Chain entry live State)
open Decided (fixedWords)
open Burnside253.Step (withRoots)
variable {m n k N K i j d : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {O Y : Config m} {p q : ℕ → ℕ} {g : Cube T (withRoots T) hn N p O}
    {f : Cube T (withRoots T) hn K q Y} {A B : Chain} {L U M V X Z : Wd m} {x : State}

theorem Cube.rich_carried (g : Cube T (withRoots T) hn N p O) (hi : On N i)
    (seen : g.Carried x i) : Square.Rich (nextRoots T hn) (g.v x).w (p i) ((g.v x).s i) := by
  apply rich_iff_mark.mpr
  by_cases basic : ∀ l r, ¬g.mark (Cube.patch i l (x i) r) i 85
  · rcases seen basic with full|⟨mk,_⟩
    · exact Marked.weaken (d:=5) full
    exact mk
  push Not at basic
  obtain ⟨l,r,yes⟩ := basic
  let y := Function.update x (i+1) r
  have pos := hi.1
  have mark : g.mark (Function.update y (i-1) l) i 85 := by
    rw [g.mark_reduce hi]
    simp only [y,Function.update_self,Function.update_of_ne (show i ≠ i-1 by omega),
      Function.update_of_ne (show i ≠ i+1 by omega),Function.update_of_ne (show i+1 ≠ i-1 by omega)]
    exact yes
  have mid : g.mark y i 65 := g.mark_slide hi y (j:=i-1) (.inr (by omega)) l (by decide) mark
  exact g.mark_slide hi x (j:=i+1) (.inl rfl) r (by decide) mid

namespace Records
variable (h : Records g A) (ix : Index (nextRoots T hn) N p O)
  (tg : ∀ i, live A i → (entry A i).tie = g.priority listCode i)
include h ix tg

theorem transfer_count [st : Stable T] (hf : Records f B) (iy : Index (nextRoots T hn) K q Y)
    (tf : ∀ i, live B i → (entry B i).tie = f.priority listCode i) (w : Y.w = O.w) :
    (g.unmarkedActive (Incoming.solve A n)).card ≤ (f.shortSites (Incoming.solve B n)).card := by
  have c : Contact g f zero := ⟨by rw [g.start];exact w.symm⟩
  have ga := h.force_valid
  have gb := hf.force_valid
  have pin := c.pin_left208 h ga iy st.mix (by have := st.lb;omega)
  have pin' := c.edge_right208 st.mix ix hf st.lb
  have same := c.edge_sync h hf pin pin' listCode_injective st.ho st.hs st.hk tg tf
  have bits : MatchBits N K (g.v zero) Y (Incoming.solve A n) (Incoming.solve B n) := by
    refine ⟨?_,?_,?_⟩
    · intro i j hit
      have eq := same.solve_eq (ga.relabel zero) gb hit
      rw [ga.relabel_solve zero (h.isOn.mpr hit.1)] at eq
      exact eq
    · intro i hi active
      by_contra! miss
      have e := (pin i (((Incoming.relabel_mirror A zero).places i).mpr (h.isOn.mpr hi)) miss).1
      rw [ga.relabel_solve zero (h.isOn.mpr hi)] at e
      exact Bool.noConfusion (active.symm.trans e)
    · intro j hj active
      by_contra! miss
      rw [(pin' j (hf.isOn.mpr hj) miss).1] at active
      contradiction
  have after := c.after_iff bits
  let a := Incoming.solve A n
  let b := Incoming.solve B n
  have out : (g.v a).w = (f.v b).w := after.1
  have lift (i : ℕ) (hi : i ∈ g.unmarkedActive a) :
      ∃ j ∈ f.shortSites b, MatchSites N K (g.v a) (f.v b) i j := by
    obtain ⟨⟨on,bit⟩,lost⟩ := Cube.mem_unmarkedActive.mp hi
    obtain ⟨j,hit⟩ := bits.2.1 _ on bit
    have next : MatchSites N K (g.v a) (f.v b) i j := (after.2 _ _).mp hit
    refine ⟨j,Cube.mem_shortSites.mpr ⟨⟨hit.2.1,(bits.1 i j hit).symm.trans bit⟩,?_⟩,next⟩
    intro seen
    obtain ⟨eq,per⟩ := next.span_period (g.valid _).toOrdered (f.valid _).toOrdered out
    apply lost
    rw [eq,per,out]
    exact f.rich_carried hit.2.1 seen
  choose! send inside hits using lift
  apply Finset.card_le_card_of_injOn send
  · exact fun _ hi => inside _ hi
  intro i hi j hj eq
  have hs := hits i hi
  rw [eq] at hs
  exact hs.left_unique (hits _ hj) (g.valid _).toOrdered

theorem short_count203 [Stable T] [Splice6 T] (lb : 191 ≤ n)
    (ha : X ∈ fixedWords T) (hb : Z ∈ fixedWords T)
    (pre : U <+: X) (suf : V <:+ Z) (e : O.w = U++M++V)
    (seam : Seam (nextRoots T hn) U M V)
    (window : CheapInput T hn X Z O.w) :
    (g.unmarkedActive (Incoming.solve A n)).card ≤ 2 := by
  have comp := Computed.make g ix h tg
  rcases window with high|⟨U',M',V',e',l,r,thin⟩
  · obtain ⟨K,q,Y,B,f,iy,w,hf,tf,front,back,_⟩ :=
      flex_ends (d:=U.length) (e:=V.length) hn comp (by rw [e,List.length_append,List.length_append];omega)
    exact (h.transfer_count ix tg hf iy tf w).trans (f.short_count iy high ha hb pre suf (w.trans e) seam _)
  obtain ⟨K,q,Y,B,f,iy,w,hf,tf,front,back,_⟩ :=
    flex_ends (d:=U'.length) (e:=V'.length) hn comp (by rw [e',List.length_append,List.length_append];omega)
  apply le_trans (h.transfer_count ix tg hf iy tf w)
  let s := f.shortSites (Incoming.solve B n)
  by_cases ne : s.Nonempty
  · let a := s.min' ne
    let b := s.max' ne
    have sa : a ∈ s := s.min'_mem ne
    have sb : b ∈ s := s.max'_mem ne
    have sub : s ⊆ {a,b} := by
      intro t ht
      have lo : a ≤ t := s.min'_le t ht
      have up : t ≤ b := s.le_max' t ht
      rcases lo.eq_or_lt with rfl|lo
      · simp
      rcases up.eq_or_lt with rfl|up
      · simp
      exact (f.no_three203 iy lb ha hb l r (w.trans e') thin sa ht sb lo up).elim
    exact (Finset.card_le_card sub).trans ((Finset.card_insert_le a {b}).trans (by simp))
  change s.card ≤ 2
  rw [Finset.not_nonempty_iff_eq_empty.mp ne]
  decide

#print axioms transfer_count
#print axioms short_count203
end Records
end Burnside253.Paths.Track
end

-- Burnside253/NextBoundCover
section
-- SPDX-License-Identifier: GPL-3.0-only





namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows WindowTurn
open Track
open Square (Span Bar)
open Descending (State)
variable {m n k N i j d : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {A : Descending.Chain} {X : Wd m} {one : 1 ≤ n} {p : ℕ → ℕ} {O : Config m}
    {L U F : Wd m} {I : Span} {x : State}

/-- A fixed comparison word supplies the opposite column for every active
source strictly before the last visible mark, even at the lower exponent. -/
theorem covered_left_fixed [Burnside253.Paths.Hub.Stable T] {g : Cube T (Burnside253.Step.withRoots T) one N p O}
    (h : Records g A) (ix : Index (nextRoots T one) N p O)
    [Forward ix U.length] (hn : 191 ≤ n) (fixed : X ∈ Decided.fixedWords T) (left : U <+: X)
    (pre : U <+: O.w)
    (miss : ¬ ReachesLeft (g.v x).w U F) (hi : On N i)
    (room : (O.s i).start+31*p i ≤ U.length)
    (long : Square.Rich (nextRoots T one) (g.v x).w (p i) ((g.v x).s i))
    (after : F.length ≤ ((g.v x).s i).start) :
    ∃ j, FirstTurn N x j ∧ j ≤ i ∧ (j = i ∨ g.Carried x j) ∧
      ∀ {d I}, Bar (nextRoots T one) (g.v x).w d I →
        21*d ≤ I.width → F.length ≤ I.start → ((g.v x).s j).start ≤ I.start := by
  obtain ⟨Z,ez⟩ := pre
  have base := g.valid zero
  rw [g.start] at base
  have yes : ∃ j, On N j ∧ j ≤ i ∧ x j = true := by
    by_contra! none
    have past : ∀ t ∈ active N x, i < t := by
      intro t h
      obtain ⟨on,bit⟩ := mem_active.mp h
      exact lt_of_not_ge fun le => (none t on le) bit
    obtain ⟨st,_,copy⟩ := g.first32 hi x past
    have per := (base.bar i hi).pos
    have len : (O.s i).start+25*p i ≤ U.length := by omega
    rw [← ez,List.take_append_of_le_length len] at copy
    apply miss
    refine ⟨_,List.take_prefix ((O.s i).start+25*p i) (g.v x).w,?_,?_⟩
    · rw [copy];exact List.take_prefix _ _
    rw [copy,List.length_take]
    omega
  obtain ⟨t,ht,le,bit⟩ := yes
  obtain ⟨j,first⟩ := first_turn (x:=x) ⟨t,ht,bit⟩
  have ji : j ≤ i := by
    by_contra! late
    rw [first.2.2 t ht (le.trans_lt late)] at bit
    contradiction
  have start := (base.lt j i first.1 hi)
  have early : (O.s j).start ≤ U.length := by
    rcases ji.eq_or_lt with rfl|lt
    · omega
    exact (start lt).le.trans (by omega)
  refine ⟨j,first,ji,?_,?_⟩
  · rcases ji.eq_or_lt with rfl|lt
    · exact .inl rfl
    apply Or.inr
    exact h.long_before ix hn fixed ⟨Z,ez⟩ left first.1 hi lt (by omega) first.2.1
  · intro d I h w r
    by_contra! lt
    have loss := first.loss g miss (by rw [← ez,List.take_append_of_le_length early]) h lt
    unfold Span.stop at loss
    omega

end Burnside253.Paths.Hub
end

-- Burnside253/NextLeftQuery
section
-- SPDX-License-Identifier: GPL-3.0-only




/-! In the trimmed case the final unchanged column still determines
requests until the first continuing query. A head whose winner changed
there has a large opposite entry in the old minimum column. -/
namespace Burnside253.Incoming
open Descending Adaptive
open Paths (zero)
variable {A B : Chain} {n : ℤ} {i j u : ℕ}

namespace PrefixMatch
variable (h : PrefixMatch A B u)
include h

theorem head_column (fixed : ZeroTest B n) (lo : 0 < i) (hi : i+1 = u)
    (sil : silent A i true ↔ silent B i true)
    (ch : HeadChange A n i) :
    ¬silent A i true ∧
      (((entry A i).p < (entry A (i+1)).p ∧ HeadChange A n (i+1)) ∨
        TestChange A B n (i+1)) := by
  have lft : silent A i false ↔ silent B i false := by
    have ha := h.lastA.2
    have hb := h.lastB.2
    have both : live A (next i false) ↔ live B (next i false) := by simp [next,live];omega
    simp only [silent,flat,site,both,h.read (i:=i) (by omega),h.read (i:=next i false) (by simp [next];omega)]
  have left : allow A n (solve A n) i false = allow B n zero i false := by
    have prev : next i false < u := by simp [next];omega
    funext s
    rw [allow_zero,allow]
    simp only [lft,h.left prev,← h.read prev,← h.read (by omega : i < u)]
    rw [show next i false = i-1 from rfl]
    split
    · rfl
    split
    · next gt => rw [ch.2.resolve_left gt.not_ge];cases s <;> rfl
    · rfl
  have diff : allow A n (solve A n) i true ≠ allow B n zero i true := by
    intro eq
    have opp : step A n (solve A n) i = step B n zero i := by
      simp only [step,h.liveA lo (by omega),h.liveB lo (by omega),↓reduceIte,left,eq,
        pick,optimal,basis,site,h.paidAt (i:=i) (by omega),h.read (i:=i) (by omega)]
    rw [← solve_eq,ch.1,fixed _ (h.liveB lo (by omega))] at opp
    contradiction
  have cmp (b : Bool) : allow B n zero i true b = if silent A i true then !b
      else if (entry A i).p < (entry A (i+1)).p then !b else
        request n (walk B (i+1) true) 0 b := by
    simp only [allow_zero,← sil,← h.read (i:=i) (by omega),← h.period (i:=next i true) hi.le]
    rfl
  have snd : ¬silent A i true := by
    intro e
    apply diff
    funext b
    rw [cmp,allow,ite_eq_left e,ite_eq_left e]
  refine ⟨snd,?_⟩
  by_cases gt : (entry A i).p < (entry A (i+1)).p
  · left
    refine ⟨gt,?_,.inl (by simpa only [Nat.add_sub_cancel] using gt.le)⟩
    apply Bool.eq_true_of_not_eq_false
    intro no
    apply diff
    funext b
    rw [cmp,allow,ite_eq_right snd,ite_eq_right snd,show next i true = i+1 from rfl,ite_eq_left gt,ite_eq_left gt,no]
    cases b <;> rfl
  · right
    by_contra none
    apply diff
    funext b
    rw [cmp,allow,ite_eq_right snd,ite_eq_right snd,show next i true = i+1 from rfl,ite_eq_right gt,ite_eq_right gt]
    exact not_ne_iff.mp fun ne => none ⟨0,b,ne⟩


end PrefixMatch
end Burnside253.Incoming

namespace Burnside253.Paths.Track.Records.Trimmed
open Descending Adaptive Incoming
variable {A B : Chain} {n : ℤ} {i j u : ℕ}
variable (t : Trimmed A B u)
include t

theorem seen (lin : linearly A) (lin' : linearly B) (fixed : ZeroTest B n)
    (lo : 0 < i) (head : HeadChange A n i) (start : i ≤ u) :
    Seen A B n u := by
  rcases start.eq_or_lt with rfl|lt
  · exact .inl head
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero t.pref.lastA.1.ne'
  have seen := t.pref.seen_all fixed lo head (show i ≤ j by omega) (by omega)
  rcases seen with head'|test
  · have sil : silent A j true ↔ silent B j true := by
      have both : live A (j+1) ↔ live B (j+1) := iff_of_true t.pref.lastA t.pref.lastB
      have left : flat (site A j true) ↔ flat (site B j true) := by
        simp only [flat,site,t.pref.read (i:=j) (by omega)]
      simp only [silent,both,left,Bool.not_true,show next j true = j+1 from rfl,
        t.pref.end_left t.col lin lin']
    rcases (t.pref.head_column fixed (by omega) rfl sil head').2 with ⟨_,ch⟩|ch
    · exact .inl ch
    · exact .inr ch
  exact .inr (t.pref.test_more (by omega) (by omega) test).2.1

theorem continues (test : TestChange A B n u) :
    ∃ k s, (atSite A u true).calc.Continues n (phase (atSite A u true) k) s := by
  obtain ⟨k,s,diff⟩ := test
  refine ⟨k,s,?_⟩
  intro same
  have cmp := t.pref.shared_test t.payCol n k s
  have f : flat (atSite B u true).t := t.payFlat
  have eq := calc_flat (n:=n) (c:=atSite B u true) f (phase (atSite B u true) k) s
  apply diff
  rw [walk_eq t.pref.lastA,walk_eq t.pref.lastB,request_flat (c:=atSite B u true) f,
    request,ite_eq_left same]
  exact cmp.trans eq

theorem sound (v : Incoming.Valid A n) (w : Incoming.Valid B n)
    (fixed : ZeroTest B n) (hu : live A (u+1))
    (lo : 0 < i) (bit : Incoming.solve A n i = true) (start : i ≤ u) :
    ¬ silent A u true := by
  intro stop
  have flatA := (stop.resolve_left (not_not.mpr hu)).1
  have eq : (entry A u).F = (entry B u).F := by
    funext l b r
    cases r
    · exact t.col l b
    exact (flatA l b).symm.trans ((t.col l b).trans (t.flatB l b))
  have paid : (paySite A u true).F = (paySite B u true).F := by
    funext l b r
    cases r
    · exact t.payCol l b
    exact (paid_of_flat flatA l b).symm.trans ((t.payCol l b).trans (t.payFlat l b))
  have test (z : ℕ) (lz : 0 < z) (le : z ≤ u) : Incoming.step A n zero z = false :=
    (t.pref.flat_step v w eq paid flatA (fun l r v _ _ _ => t.tie l r v) lz le).trans
      (fixed z (t.pref.liveB lz le))
  have no := segment_zero t.pref.lastA test (.inl stop) lo start
  exact Bool.noConfusion (no.symm.trans bit)

end Burnside253.Paths.Track.Records.Trimmed
end

-- Burnside253/NextLeftLimit
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! A periodic obstruction may use the last shared site as its
endpoint. Its own entry is never queried: the last observed cell
uses that site's period, which is still common. -/
namespace Burnside253.Incoming.PrefixMatch
open Descending Adaptive
variable {A B C : Chain} {n : ℤ} {i j t u a b c r d : ℕ}
    {R : ℕ → ℕ → Prop}
variable (h : PrefixMatch A B u)
include h

variable (fixed : ZeroTest B n) (head : HeadChange A n i) (lo : 0 < i)
    (p : Paired (relabel A (solve A n)) C R) (ord : OrderedPairs R)
    (full : ∀ j, i ≤ j → j ≤ u → ∃ t, R j t)
    (sound : ∀ j, i ≤ j → j < u → ¬ silent A j true)
include p ord full sound

omit h in
theorem follow_closed (start : i ≤ t) (hit : R t a) (ok : t+d ≤ u) :
    R (t+d) (a+d) := by
  induction d with
  | zero => exact hit
  | succ d ih =>
    have before := ih (by omega)
    have snd := sound (t+d) (by omega) ok
    obtain ⟨v,hv⟩ := full (t+d+1) (by omega) ok
    by_contra bad
    exact snd (((relabel_mirror A (solve A n)).silent_iff
      (p.places _ _ before).1 true).mp (p.silent_gap (d:=true) ord before hv bad))

omit h in
theorem range_closed (start : i ≤ t) (hit : R t a) (last : R b c) (stop : b ≤ u) (le : a ≤ c) :
    t+(c-a) = b := by
  have tb : t ≤ b := le_of_not_gt fun gt => le.not_gt ((ord _ _ _ _ last hit).mp gt)
  have pair := follow_closed p ord full sound start hit (show t+(b-t) ≤ u by omega)
  rw [Nat.add_sub_of_le tb] at pair
  have := (p.unique _ _ _ _ pair last).mp rfl
  omega

end Burnside253.Incoming.PrefixMatch
end

-- Burnside253/NextTightQuery
section
-- SPDX-License-Identifier: GPL-3.0-only





/-! A query entering the first internal site with arbitrary counter
uses at most three blocks. A chain of winning heads must instead
reach a non-increase within one block and start a query at zero, for
which two blocks suffice. Both estimates include the trimmed column. -/
namespace Burnside253.Incoming.PrefixMatch
open Descending Adaptive
open Paths.Track.Records (Trimmed)
open Paths (zero)
variable {A B C : Chain} {n : ℤ} {i j t u a b c r d : ℕ}
    {R : ℕ → ℕ → Prop}

/-- The outermost query can use a column with only its zero bit shared. -/
def EndTest (A B : Chain) (n : ℤ) (u : ℕ) : Prop :=
  ∀ k s, request n (walk A u true) k s ≠ request n (walk B u true) k s →
    (atSite A u true).calc.Continues n (phase (atSite A u true) k) s

theorem end_test (pref : PrefixMatch A B (u+1)) : EndTest A B n u := by
  intro k s ne
  have pos := pref.lastA.1
  by_cases hu : 0 < u
  · have lt := Nat.lt_succ_self u
    rw [walk_eq (pref.liveA hu lt.le),walk_eq (pref.liveB hu lt.le),←pref.cell lt] at ne
    intro same
    rw [request,request,ite_eq_left same,ite_eq_left same] at ne
    exact ne rfl
  obtain rfl : u = 0 := by omega
  exact (ne rfl).elim

/-- The ordinary test immediately after the first non-increase
starts at counter zero, even when the head itself was reached late. -/
theorem starts_zero (h : PrefixMatch A B u) (fixed : ZeroTest B n)
    (lo : 0 < i) (hi : i+1 < u) (head : HeadChange A n i)
    (drop : (entry A (i+1)).p ≤ (entry A i).p) :
    ∃ s, request n (walk A (i+1) true) 0 s ≠ request n (walk B (i+1) true) 0 s := by
  have left : allow A n (solve A n) i false = allow B n zero i false := by
    have prev : next i false < u := by simp [next];omega
    funext s
    rw [allow_zero,allow]
    simp only [h.quiet hi,h.left prev,← h.read prev,← h.read (by omega : i < u)]
    rw [show next i false = i-1 from rfl]
    split
    · rfl
    split
    · next gt => rw [head.2.resolve_left gt.not_ge];cases s <;> rfl
    · rfl
  have diff : allow A n (solve A n) i true ≠ allow B n zero i true := by
    intro eq
    have opp : step A n (solve A n) i = step B n zero i := by
      simp only [step,h.liveA lo (by omega),h.liveB lo (by omega),↓reduceIte,left,eq,
        pick,optimal,basis,site,h.paidAt (i:=i) (by omega),h.read (i:=i) (by omega)]
    rw [← solve_eq,head.1,fixed _ (h.liveB lo (by omega))] at opp
    contradiction
  have cmp (b : Bool) : allow B n zero i true b = if silent A i true then !b
      else if (entry A i).p < (entry A (i+1)).p then !b else
        request n (walk B (i+1) true) 0 b := by
    simp only [allow_zero,← h.quiet hi,← h.read (i:=i) (by omega),← h.read (i:=next i true) hi]
    rfl
  by_contra! same
  apply diff
  funext b
  rw [cmp,allow,show next i true = i+1 from rfl,ite_eq_right drop.not_gt,
    ite_eq_right drop.not_gt,same]

theorem first_zero (h : PrefixMatch A B u) (fixed : ZeroTest B n)
    (lo : 0 < i) (last : i+r < u) (hr : 0 < r)
    (head : HeadChange A n i) (same : (entry A (i+r)).p = (entry A i).p) :
    ∃ v, i < v ∧ v ≤ i+r ∧ ∃ s,
      request n (walk A v true) 0 s ≠ request n (walk B v true) 0 s := by
  obtain ⟨z,l,hz,drop⟩ := drop_between (p:=fun j => (entry A j).p)
    (show i < i+r by omega) same
  suffices stop : ∃ j, i ≤ j ∧ j ≤ z ∧ HeadChange A n j ∧
      (entry A (j+1)).p ≤ (entry A j).p from by
    obtain ⟨j,lj,uj,hj,dj⟩ := stop
    exact ⟨j+1,by omega,by omega,h.starts_zero fixed (by omega) (by omega) hj dj⟩
  by_contra bad
  have all (j : ℕ) (low : i ≤ j) (le : j ≤ z) : HeadChange A n j := by
    induction j,low using Nat.le_induction with
    | base => exact head
    | succ j lj ih =>
      have ch := ih (by omega)
      have higher : (entry A j).p < (entry A (j+1)).p := by
        by_contra! nothi
        exact bad ⟨j,lj,by omega,ch,nothi⟩
      have left : allow A n (solve A n) j false = allow B n zero j false := by
        have prev : next j false < u := by simp [next];omega
        funext s
        rw [allow_zero,allow]
        simp only [h.quiet (i:=j) (by omega),h.left prev,← h.read prev,
          ← h.read (by omega : j < u)]
        rw [show next j false = j-1 from rfl]
        split
        · rfl
        split
        · next gt => rw [ch.2.resolve_left gt.not_ge];cases s <;> rfl
        · rfl
      refine ⟨Bool.eq_true_of_not_eq_false ?_,.inl (by simpa only [Nat.add_sub_cancel] using higher.le)⟩
      intro off
      have right : allow A n (solve A n) j true = allow B n zero j true := by
        funext s
        simp only [allow,← h.quiet (i:=j) (by omega),
          ← h.read (i:=j) (by omega),← h.read (i:=j+1) (by omega),
          show next j true = j+1 from rfl,higher,off,↓reduceIte]
        cases s <;> simp [zero]
      have opp : step A n (solve A n) j = step B n zero j := by
        simp only [step,h.liveA (show 0 < j by omega) (by omega),h.liveB (show 0 < j by omega)
          (by omega),↓reduceIte,left,right,pick,optimal,basis,site,h.paidAt (i:=j) (by omega),h.read (i:=j) (by omega)]
      rw [← solve_eq,ch.1,fixed _ (h.liveB (by omega) (by omega))] at opp
      contradiction
  exact bad ⟨z,l,le_rfl,all z l le_rfl,drop⟩

private theorem rename_cont (x : State) (liveA : live A i) {k : ℕ} {s : Bool}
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

private theorem through (x : State) {k : ℕ} {s : Bool}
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
  refine ⟨_,rename_cont x (alive j hj) (k:=idx T k j) (s:=v) ?_⟩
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


theorem no_repeat_three (v : Valid A n) (fixed : ZeroTest B n)
    (lo : 0 < i) (ch : HeadChange A n i)
    (x : State) (start : i ≤ t) (hr : 0 < r) (stop : t+3*r+1 ≤ u+1)
    (per : ∀ j, t < j → j+r < t+3*r+1 →
      atSite (relabel A x) (j+r) true = atSite (relabel A x) j true) : False := by
  have seen := pref.seen_all fixed lo ch (show i ≤ t+1 by omega) (by omega)
  rcases seen with head|⟨k,s,test⟩
  · have same : (entry A (t+1+r)).p = (entry A (t+1)).p := by
      have per' := congrArg (fun z : Cell => z.t.p) (per (t+1) (by omega) (by omega))
      change (entry (relabel A x) (t+1+r)).p = (entry (relabel A x) (t+1)).p at per'
      rw [(relabel_mirror A x).periods,(relabel_mirror A x).periods] at per'
      exact per'
    obtain ⟨j,lj,hj,s,test⟩ := pref.first_zero fixed (by omega) (by omega) hr head same
    apply through pref end' x test (d:=2*r) (by omega) (by omega) hr le_rfl (.inr rfl) _ v
    intro y hy
    rw [← Nat.add_assoc]
    exact per _ (by omega) (by omega)
  · apply through pref end' x test (d:=3*r) (by omega) (by omega) hr (by omega) (.inl le_rfl) _ v
    intro y hy
    rw [← Nat.add_assoc]
    exact per _ (by omega) (by omega)

end Burnside253.Incoming.PrefixMatch
end

-- Burnside253/NextOneEdgePath
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Four equal periods at the leading edge of a query. The query
cannot begin at the first one. Its predecessor interacts with the
first site, and that site's incoming cell differs from the next. -/
namespace Burnside253.Incoming.PrefixMatch
open Descending Adaptive
variable {A B C : Chain} {n : ℤ} {i j t u a b c r d s : ℕ}
    {R : ℕ → ℕ → Prop}
private theorem edge_cont (x : State) (liveA : live A i) {k : ℕ} {s : Bool}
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

private theorem edge_through (x : State) {k : ℕ} {s : Bool}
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
  refine ⟨_,edge_cont x (alive j hj) (k:=idx T k j) (s:=v) ?_⟩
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


theorem edge_four (fixed : ZeroTest B n) (head : HeadChange A n i) (lo : 0 < i)
    (p : Paired (relabel A (solve A n)) C R) (ord : OrderedPairs R)
    (full : ∀ j, i ≤ j → j ≤ u+1 → ∃ t, R j t)
    (sound : ∀ j, i ≤ j → j < u+1 → ¬ silent A j true)
    (v : Valid A n) (pay : PaidBlock (relabel A (solve A n)) C R) (first : R i s) (bs : s ≤ a)
    (last : R (u+1) (a+3)) (per : Repeated C a (a+3) 1) :
    s < a ∧ live C (a-1) ∧ ¬silent C (a-1) true ∧ atSite C a true ≠ atSite C (a+1) true := by
  have len := range_closed p ord full sound le_rfl first last le_rfl (by omega)
  let z := i+(a-s)
  have zu : z+2=u := by unfold z; omega
  have iz : i ≤ z := by unfold z; omega
  have align (j : ℕ) (lj : s ≤ j) (hj : j ≤ a+3) : R (i+(j-s)) j := by
    have h := follow_closed p ord full sound le_rfl first (show i+(j-s) ≤ u+1 by omega)
    rwa [Nat.add_sub_of_le lj] at h
  have h₀ : R z a := align a bs (by omega)
  have h₁ : R (z+1) (a+1) := by
    rw [show z+1=i+(a+1-s) by unfold z; omega]
    exact align _ (by omega) (by omega)
  have h₂ : R (z+2) (a+2) := by
    rw [show z+2=i+(a+2-s) by unfold z; omega]
    exact align _ (by omega) (by omega)
  have h₃ : R (z+3) (a+3) := by rwa [show z+3=u+1 by omega]
  have c₁ := p.block_cell pay h₁ (by simpa using h₀) h₂
  have c₂ := p.block_cell pay h₂ (by simpa using h₁) h₃
  have dup : atSite (relabel A (solve A n)) (z+2) true =
      atSite (relabel A (solve A n)) (z+1) true :=
    c₂.trans ((per.cell (i:=a+1) (by omega) (by omega)).trans c₁.symm)
  have lt : s < a := by
    by_contra! bad
    have start : z = i := by unfold z; omega
    have p₁ := p.period _ _ h₁
    have p₀ := p.period _ _ h₀
    rw [(relabel_mirror A (solve A n)).periods] at p₁ p₀
    have drop : (entry A (z+1)).p ≤ (entry A z).p :=
      (p₁.trans ((per.per _ le_rfl (by omega)).trans p₀.symm)).le
    obtain ⟨b,ne⟩ := pref.starts_zero fixed (by omega) (by omega) (start.symm ▸ head) drop
    refine edge_through pref end' (solve A n) ne (r:=1) (d:=2) (by omega) (by omega)
      (by decide) (by decide) (.inr rfl) ?_ v
    intro j hj
    obtain rfl : j = 0 := by omega
    exact dup
  have prev : R (z-1) (a-1) := by
    rw [show z-1=i+(a-1-s) by unfold z; omega]
    exact align _ (by omega) (by omega)
  have first' : R (next (z-1) true) (next (a-1) true) := by
    rw [next,next,ite_eq_left rfl,ite_eq_left rfl,Nat.sub_add_cancel (by omega),
      Nat.sub_add_cancel (by omega)]
    exact h₀
  have room : i ≤ z-1 := by unfold z; omega
  refine ⟨lt,(p.places _ _ prev).2,?_,?_⟩
  · intro quiet
    exact sound (z-1) room (by omega)
      (((relabel_mirror A (solve A n)).silent_iff (p.places _ _ prev).1 true).mp
        ((p.quiet (d:=true) prev first').mpr quiet))
  · intro same
    have eq := (p.block_cell pay h₀ prev h₁).trans (same.trans c₁.symm)
    apply pref.no_repeat_three end' v fixed lo head (solve A n) room (r:=1)
      (by decide) (by omega)
    intro j lj hj
    rcases (show j = z ∨ j = z+1 by omega) with rfl|rfl
    · exact eq.symm
    · exact dup

end Burnside253.Incoming.PrefixMatch
end

-- Burnside253/NextLeft
section
-- SPDX-License-Identifier: GPL-3.0-only






/-! A first winning turn propagates through every site preceding a
mark whose first 42 periods lie in the common prefix. This applies
to an arbitrary interior mark, including one absent from the comparison
index. No hypothesis is made about the rest of the product. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Square (Bar Span)
open Descending (Chain entry live site flat)
open Burnside253.Step (withRoots)
variable {m n k N M K u j i r t a b c : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {L U Q : Wd m} {O O' Y : Config m} {p q v : ℕ → ℕ}
    {A B C : Chain} {g : Cube T (withRoots T) hn N p O}
    {f : Cube T (withRoots T) hn M q O'} {l : Cube T (withRoots T) hn K v Y}

theorem Records.sound_through (h : Records g A)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (v : Incoming.Valid B n) (fixed : Incoming.ZeroTest B n)
    (u : Incoming.PrefixMatch A B r) (first : FirstTurn N (Incoming.solve A n) i)
    (lo : i ≤ j) (hi : j < r) : ¬ Descending.silent A j true := by
  intro silent
  have lj := first.1.1.trans_le lo
  have hj := u.liveA lj hi.le
  have pref : Incoming.PrefixMatch A B j :=
    ⟨hj,u.liveB lj hi.le,fun _ l _ => u.per _ l (by omega),fun _ l _ => u.eq _ l (by omega)⟩
  have quiet := (silent.resolve_left
    (not_not.mpr (u.liveA (Nat.succ_pos j) hi))).1
  have tie (l r s) : (entry A j).tie l r = (entry B j).tie l s := by
    rw [← u.read hi,tg _ hj]; rfl
  have off (t) (p : 0 < t) (t₁ : t ≤ j) : Incoming.step A n zero t = false :=
    (pref.flat_step h.force_valid v (by rw [u.read hi]) (by rw [u.paidAt hi]) quiet
      (fun l r s _ _ _ => tie l r s) p t₁).trans (fixed t (pref.liveB p t₁))
  have eq := Incoming.segment_zero hj off (.inl silent) first.1.1 lo
  exact Bool.noConfusion (eq.symm.trans first.2.1)

def Cube.Shown (g : Cube T (withRoots T) hn N p O) (x : Descending.State) (j : ℕ) : Prop :=
  g.Carried x j ∨ (g.mark x j 45 ∧
    ¬∀ l r, g.w (Cube.patch j l (x j) r) j ≤ 72*p j)

theorem Contact.hit_shown [Stable T] {x : Descending.State} (ct : Contact g l x)
    (il : Index (nextRoots T hn) K v Y) (on : On N j) (seen : g.Shown x j) :
    ∃ a, MatchSites N K (g.v x) Y j a := by
  rcases seen with taken|⟨mark,high⟩
  · exact ct.hit_rich il on taken
  by_contra! miss
  apply high
  intro a b
  exact (g.dropped_row Stable.mix on l il ct.word
    (fun t ht e => miss t ⟨on,ht,e.symm⟩) mark
    (Cube.patch j a (x j) b) (by simp [Cube.patch])).le

namespace Records
theorem Trimmed.wide {z : ℤ} (trim : Trimmed A B u) (v : Incoming.Valid A z)
    (w : Incoming.Valid B z) (fixed : Incoming.ZeroTest B z) (lb : 191 ≤ z)
    (seen : Incoming.Seen A B z u) (l b : Bool)
    (small : (entry A u).F l (Incoming.solve A z u) b ≤ 46*((entry A u).p:ℤ) ∨
      ∀ a r, (entry A u).F a (Incoming.solve A z u) r ≤ 72*((entry A u).p:ℤ))
    (bound : ∀ a r, (Incoming.paySite A u true).F a (Incoming.solve A z u) r <
      (Incoming.paySite A u true).F a (!Incoming.solve A z u) r) : False := by
  rcases seen with head|test
  · rw [head.1] at bound
    obtain ⟨x,y,best⟩ := w.best trim.pref.lastB
    have least := best.low x best.left y best.right (!Incoming.solve B z u)
    rw [Incoming.zero_iff.mpr fixed] at least
    have col (s : Bool) : (Incoming.paySite B u true).F x s y =
        (Incoming.paySite A u true).F x s false := by
      rw [trim.payCol]
      cases y
      · rfl
      exact (trim.payFlat x s).symm
    simp only [zero,Bool.not_false,col] at least
    exact (bound x false).not_ge least
  obtain ⟨k,s,c⟩ := trim.continues test
  rcases small with small|row
  swap
  · have key := v.force72 trim.pref.lastA (by omega) (d:=true) (s:=Incoming.solve A z u) row k s
    exact c ((key false).trans (key true).symm)
  have key := v.force92 trim.pref.lastA lb (d:=true) (l:=l) (s:=Incoming.solve A z u)
    (b:=b) small bound k s
  exact c ((key false).trans (key true).symm)

/-- The row test transfers directly to richness at the actual neighbours. -/
theorem rich_of_bound (h : Records g A) (on : On N j) (lb : 191 ≤ n)
    (width : ∀ a b, ((entry A j).F a (Incoming.solve A n j) b ≤ 46*((entry A j).p:ℤ) ∨
          ∀ l r, (entry A j).F l (Incoming.solve A n j) r ≤ 72*((entry A j).p:ℤ)) →
      (∀ y z, (Incoming.paySite A j true).F y (Incoming.solve A n j) z <
          (Incoming.paySite A j true).F y (!Incoming.solve A n j) z) → False) :
    g.Shown (Incoming.solve A n) j := by
  let z := Incoming.solve A (n:ℤ)
  by_cases taken : g.Carried z j
  · exact .inl taken
  have low := h.untagged_carried on (x:=z) taken
  have cutoff := width (z (j-1)) (z (j+1))
  refine .inr ⟨?_,?_⟩
  swap
  · intro row
    apply cutoff (.inr ?_) (fun l r => h.paid_low h.force_valid (h.isOn.mpr on) lb (low l r))
    intro l b
    rw [h.reading _ (h.isOn.mpr on),h.period _ (h.isOn.mpr on)]
    exact_mod_cast row l b
  by_contra missing
  have small : g.w z j < 46*p j :=
    lt_of_not_ge (fun w => missing (Marked.of_long ((g.valid z).bar _ on) w))
  have a : Sweep.len A z j ≤ 46*(entry A j).p := by
    rw [h.period _ (h.isOn.mpr on),h.length_at (h.isOn.mpr on)]
    exact_mod_cast small.le
  exact cutoff (.inl a) (fun l r => h.paid_low h.force_valid (h.isOn.mpr on) lb (low l r))

variable (h : Records g A) (hf : Records f B)
    (ix : Index (nextRoots T hn) N p O) (iy : Index (nextRoots T hn) M q O')
    (ex : O.w = L++U) (ey : O'.w = L++Q)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (tf : ∀ j, live B j → (entry B j).tie = f.priority listCode j)
variable [Forward ix L.length] [Forward iy L.length]
include h hf ix iy ex ey tg tf


/-- Agreement through every earlier index, with no hypothesis about
the final column beyond that index. -/
theorem viewer_prefix (hu : On N u) (room : (O.s u).start+11*p u ≤ L.length)
    (lo : 0 < j) (hi : j < u) : Incoming.PrefixMatch A B j := by
  have on : On N j := ⟨lo,hi.le.trans hu.2⟩
  exact h.prefix_match hf ix iy ex ey on ((ix.viewer_earlier hu on hi).trans_le room) tg tf

variable (fixed : Incoming.ZeroTest B n) (first : FirstTurn N (Incoming.solve A n) i)
    (hu : On N u) (room : (O.s u).start+42*p u ≤ L.length)
include fixed first hu room

theorem viewer_width (lb : 191 ≤ n) (lo : i ≤ j) (hi : j < u) :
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
  rcases h.viewer_tables hf ix iy ex ey tg tf hu (by omega) room with pref|trim
  · exact common pref hi
  rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|lt
  · have seen := trim.seen h.linear hf.linear fixed first.1.1 (h.head first) lo
    exact ⟨seen,trim.sound h.force_valid hf.force_valid fixed (h.isOn.mpr hu) first.1.1
        first.2.1 lo, trim.wide h.force_valid hf.force_valid fixed (by omega) seen⟩
  exact common trim.pref lt

omit fixed first hu room in
theorem viewer (lb : 191 ≤ n) (fixed : Incoming.ZeroTest B n)
    (first : FirstTurn N (Incoming.solve A n) i) (hu : On N u)
    (room : (O.s u).start+42*p u ≤ L.length) (lo : i ≤ j) (hi : j < u) :
    Incoming.Seen A B n j ∧ ¬ Descending.silent A j true ∧
      g.Shown (Incoming.solve A n) j := by
  obtain ⟨seen,sound,width⟩ := h.viewer_width hf ix iy ex ey tg tf fixed first hu room lb lo hi
  exact ⟨seen,sound,h.rich_of_bound ⟨first.1.1.trans_le lo,hi.le.trans hu.2⟩ lb width⟩

end Records
end Burnside253.Paths.Track
end

-- Burnside253/NextTight
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! The number of matched steps in a periodic region is at most
three times its period in sites. The last match may touch the
boundary where only the zero column has been retained. -/
namespace Burnside253.Incoming.PrefixMatch
open Descending Adaptive
variable {A B C : Chain} {n : ℤ} {i j t u a b c r d : ℕ}
    {R : ℕ → ℕ → Prop}
    (pref : PrefixMatch A B u) (end' : EndTest A B n u)
include pref end'
variable (fixed : ZeroTest B n) (head : HeadChange A n i) (lo : 0 < i)
    (p : Paired (relabel A (solve A n)) C R) (ord : OrderedPairs R)
    (full : ∀ j, i ≤ j → j ≤ u+1 → ∃ t, R j t)
    (sound : ∀ j, i ≤ j → j < u+1 → ¬ silent A j true)
include p ord full sound

include fixed head lo

theorem block_limit_tight (v : Valid A n) (pay : PaidBlock (relabel A (solve A n)) C R)
    (start : i ≤ t) (hit : R t a)
    (last : R b c) (stop : b ≤ u+1) (per : Repeated C a (a+3*r+1) r) :
    c < a+3*r+1 := by
  by_contra! short
  have hr := per.pos
  have eq := range_closed p ord full sound start hit last stop (by omega)
  have align (j : ℕ) (hj : j ≤ 3*r+1) := follow_closed p ord full sound start hit
    (show t+j ≤ u+1 by omega)
  have cells (j : ℕ) (lj : 0 < j) (hj : j < 3*r+1) :
      atSite (relabel A (solve A n)) (t+j) true = atSite C (a+j) true := by
    apply p.block_cell pay (align _ hj.le)
    · rw [show t+j-1 = t+(j-1) by omega,show a+j-1 = a+(j-1) by omega]
      exact align _ (by omega)
    · rw [Nat.add_assoc,Nat.add_assoc]
      exact align _ hj
  apply pref.no_repeat_three end' v fixed lo head (solve A n) start hr (by omega)
  · intro j lj hj
    have l := cells (j-t) (by omega) (by omega)
    have z := cells (j+r-t) (by omega) (by omega)
    rw [Nat.add_sub_of_le lj.le] at l
    rw [Nat.add_sub_of_le (show t ≤ j+r by omega),
      show a+(j+r-t) = a+(j-t)+r by omega] at z
    exact z.trans ((per.cell (by omega) (by omega)).trans l.symm)

end Burnside253.Incoming.PrefixMatch

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Square (Bar Span)
open Descending (Chain entry live site flat)
open Burnside253.Step (withRoots)
variable {m n k N M K u j i r t a b c : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {L U Q : Wd m} {O O' Y : Config m} {p q v : ℕ → ℕ}
    {A B C : Chain} {g : Cube T (withRoots T) hn N p O}
    {f : Cube T (withRoots T) hn M q O'} {l : Cube T (withRoots T) hn K v Y}

namespace Records
variable (h : Records g A) (hf : Records f B)
    (ix : Index (nextRoots T hn) N p O) (iy : Index (nextRoots T hn) M q O')
    (ex : O.w = L++U) (ey : O'.w = L++Q)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (tf : ∀ j, live B j → (entry B j).tie = f.priority listCode j)
include h hf ix iy ex ey tg tf


theorem viewer_limit_tight [Stable T] [Forward ix L.length] [Forward iy L.length] (lb : 191 ≤ n) (fixed : Incoming.ZeroTest B n)
    (first : FirstTurn N (Incoming.solve A n) i) (hu : On N u)
    (room : (O.s u).start+42*p u ≤ L.length)
    (ct : Contact g l (Incoming.solve A n)) (il : Index (nextRoots T hn) K v Y) (hl : Records l C)
    (start : i ≤ t) (hit : MatchSites N K (g.v (Incoming.solve A n)) Y t a)
    (last : MatchSites N K (g.v (Incoming.solve A n)) Y b c) (stop : b ≤ u)
    (per : Incoming.Repeated C a (a+3*r+1) r) : c < a+3*r+1 := by

  by_cases low : a < c
  swap
  · omega
  have lt := (ct.order _ _ _ _ hit last).mpr low
  obtain ⟨z,rfl⟩ := Nat.exists_eq_succ_of_ne_zero last.1.1.ne'
  have nz : 0 < z := by have := first.1.1;omega
  have prop (j : ℕ) (lo : i ≤ j) (hi : j < z+1) :=
    h.viewer hf ix iy ex ey tg tf lb fixed first hu room lo (hi.trans_le stop)
  have full (j : ℕ) (lo : i ≤ j) (hi : j ≤ z+1) :
      ∃ d, MatchSites N K (g.v (Incoming.solve A n)) Y j d := by
    rcases hi.eq_or_lt with rfl|lj
    · exact ⟨_,last⟩
    exact ct.hit_shown il ⟨first.1.1.trans_le lo,hi.trans last.1.2⟩ (prop j lo lj).2.2
  have sound := fun j lo hi => (prop j lo hi).2.1
  have row : Incoming.PrefixMatch A B (z+1) ∨ Trimmed A B z := by
    rcases stop.eq_or_lt with rfl|early
    · exact h.viewer_tables hf ix iy ex ey tg tf hu nz room
    · exact .inl (h.viewer_prefix hf ix iy ex ey tg tf hu (by omega) (Nat.succ_pos _) early)
  have pref := h.viewer_prefix hf ix iy ex ey tg tf hu (by omega) nz (by omega)
  have key : Incoming.PrefixMatch.EndTest A B n z := by
    rcases row with good|trim
    · exact good.end_test
    · exact fun _ _ => trim.continues_at
  exact pref.block_limit_tight key fixed (h.head first) first.1.1 (ct.paired h hl)
    ct.order full sound h.force_valid (ct.paidBlock h hl) start hit last le_rfl per

end Records
end Burnside253.Paths.Track
end
