/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.RankLoci.DeterminantRankTwoFinite
import all DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointPlaneFrame

/-! The dense support is defined by five geometric samples on a
section of the quotient. Every lift of an accepted frequency passes
the test. The two displacement/frequency dimensions are (5,5) and
(6,4). -/

public noncomputable section
open Matrix Module
namespace DimensionGrowth

private theorem rankTwo_denseQuotient {k : Type} [Field k] [IsAlgClosed k] (s : Bool)
    (H N : Mat k 3) (rank : H.rank=2) (direction : (N*H).rank=1)
    (L : Mat k 3 →ₗ[k] Vec k 8) (onto : Function.Surjective L) (S : Set (Vec k 8))
    (lifts : ∀ B : Mat k 3, L B∈S → ∀ t : k,determinantRankTwoTest s H (B+t • N)) :
    dimAtMost S ((if s then 5 else 4) : ℕ) := by
  let K := ternaryMatrixFrame k
  cases s with
  | false =>
    apply determinantCoset_quotientDimension (d:=4) L onto S _ (determinantRankTwo_denseLowFibre H N rank direction)
    intro B hb t
    change determinantRankTwoTest false H (K (K.symm B)+t • N)
    rw [K.apply_symm_apply]
    exact lifts B hb t
  | true =>
    apply determinantCoset_quotientDimension (d:=5) L onto S _ (determinantRankTwo_scalarFibre_dimension H rank)
    intro B hb
    have cond : ∃ c : k, H*(B+(0:k) • N)*H=c • H := lifts B hb 0
    change ∃ c : k,H*K (K.symm B)*H=c • H
    rw [K.apply_symm_apply]
    simpa only [zero_smul,add_zero] using cond

theorem determinantRankTwo_denseGeometry (s : Bool) :
    ∃ b, ∀ (k : Type) [Field k] [IsAlgClosed k] [NeZero (2:k)]
      (V : Vec k 8 →ₗ[k] Mat k 3) (N : Mat k 3) (L : Mat k 3 →ₗ[k] Vec k 8) (R : Vec k 8 →ₗ[k] Mat k 3),
      Function.Injective V → 2≤N.rank → (∀ h,(N*V h).trace=0) → (∀ w,L (R w)=w) → L.ker=k ∙ N →
      ∃ T : Set (Vec k (8+8)), complexity T b ∧ codimAtLeast T 6 ∧
      ∀ (h : Vec k 8) (B : Mat k 3), (V h).rank=2 → (∀ t : k,determinantRankTwoTest s (V h) (B+t • N)) →
        Fin.append h (L B)∈T := by
  obtain ⟨c,rankTest⟩ := determinantRankTwo_rankComplexity (8+8)
  obtain ⟨d,frequency⟩ := determinantRankTwoTest_complexity (8+8) s
  let a := interBudget (8+8) d 5
  obtain ⟨b,project⟩ := determinantFrame_linearImage (8+8) (8+8) (c+a+c*a)
  refine ⟨b,?_⟩
  intro k _ _ _ V N L R inj high orth right kernel
  let first : Vec k (8+8) →ₗ[k] Vec k 8 := LinearMap.pi fun i ↦ LinearMap.proj (i.castAdd 8)
  let last : Vec k (8+8) →ₗ[k] Vec k 8 := LinearMap.pi fun i ↦ LinearMap.proj (i.natAdd 8)
  let A := R.comp first
  let H := V.comp last
  let swap := (splitEndpointCoordinates k 8 8).symm.toLinearMap.comp (last.prod first)
  let f (i : Fin 5) := Infinite.natEmbedding k i.val
  have distinct : Function.Injective f := (Infinite.natEmbedding k).injective.comp Fin.val_injective
  let E (i : Fin 5) := {z | determinantRankTwoTest s (H z) (A z+f i • N)}
  let X := {z | (H z).rank=2} ∩ ⋂ i, E i
  have cx : complexity X (c+a+c*a) :=
    (rankTest k H).inter (complexity_iInter E (fun i ↦ frequency k H A (f i • N)))
  have all (z : Vec k (8+8)) (mem : z∈X) (t : k) : determinantRankTwoTest s (H z) (A z+t • N) := by
    by_contra wrong
    have four := determinantRankTwo_finiteParameters Finset.univ f distinct s (H z) (A z) N
      (fun i _ ↦ Set.mem_iInter.mp mem.2 i) ⟨t,wrong⟩
    exact (by decide : ¬5≤4) (by simpa only [Finset.card_univ,Fintype.card_fin] using four)
  let Y := last '' X
  obtain ⟨e,projection⟩ := determinantFrame_linearImage (8+8) 8 (c+a+c*a)
  have cy : complexity Y e := (projection k X last cx).1
  have leading (h : Vec k 8) (hy : h∈Y) : (V h).rank=2 ∧
      (N*V h).rank=1 ∧ (s=true → V h*(N*V h)=0) := by
    obtain ⟨z,hz,rfl⟩ := hy
    exact ⟨hz.1,determinantRankTwo_denseDirection s (H z) (A z) N hz.1 high (orth _) (all z hz)⟩
  have dimensions := determinantRankTwo_leadingDimensions V inj N high orth Y ⟨e,cy⟩
    (fun h hy ↦ ⟨(leading h hy).1,(leading h hy).2.1⟩)
  let dbase := (if s then 5 else 6 : ℕ)
  let dfibre := (if s then 5 else 4 : ℕ)
  have dy : dimAtMost Y dbase := by
    by_cases side : s=true
    · simpa [dbase,side] using dimensions.2 (fun h hy ↦ (leading h hy).2.2 side)
    · simpa [dbase,side] using dimensions.1
  have fst (w h : Vec k 8) : first (Fin.append w h)=w := funext fun i ↦ Fin.append_left w h i
  have snd (w h : Vec k 8) : last (Fin.append w h)=h := funext fun i ↦ Fin.append_right w h i
  have aeq (w h : Vec k 8) : A (Fin.append w h)=R w := congrArg R (fst w h)
  have heq (w h : Vec k 8) : H (Fin.append w h)=V h := congrArg V (snd w h)
  have rep (B : Mat k 3) : ∃ t : k, B=R (L B)+t • N := by
    have mem : B-R (L B)∈L.ker := by change L (B-R (L B))=0; rw [map_sub,right,sub_self]
    rw [kernel] at mem
    obtain ⟨t,along⟩ := Submodule.mem_span_singleton.mp mem
    exact ⟨t,by rw [along]; abel⟩
  have dim : dimAtMost X 10 := by
    have size : dbase+dfibre=10 := by cases s <;> rfl
    rw [show (10 : ℤ)=((dbase+dfibre : ℕ):ℤ) by rw [size]; rfl]
    apply incidence_dimension_over_tail (d:=dbase) (e:=dfibre) X ⟨_,cx⟩ Y dy (fun z hz ↦ ⟨z,hz,rfl⟩)
    intro h
    let Z := {w : Vec k 8 | Fin.append w h∈X}
    rcases Z.eq_empty_or_nonempty with empty|⟨w,hw⟩
    · exact Or.inl empty
    have hy : h∈Y := ⟨Fin.append w h,hw,snd w h⟩
    apply rankTwo_denseQuotient s (V h) N (leading h hy).1 (leading h hy).2.1 L
      (fun v ↦ ⟨R v,right v⟩) Z
    intro B mem t
    obtain ⟨r,br⟩ := rep B
    have test := all (Fin.append (L B) h) mem (r+t)
    rw [heq,aeq,add_smul,←add_assoc,←br] at test
    exact test
  have image := project k X swap cx
  refine ⟨swap '' X,image.1,Or.inr ⟨by decide,affineDim_le_of_dimAtMost (image.2 10 dim)⟩,?_⟩
  intro h B rank densely
  obtain ⟨r,br⟩ := rep B
  refine ⟨Fin.append (L B) h,⟨?_,Set.mem_iInter.mpr fun i ↦ ?_⟩,?_⟩
  · change (H (Fin.append (L B) h)).rank=2
    rwa [heq]
  · change determinantRankTwoTest s (H (Fin.append (L B) h)) (A (Fin.append (L B) h)+f i • N)
    have shift : R (L B)+f i • N=B+(f i-r) • N := calc
      _ = (R (L B)+r • N)+(f i-r) • N := by rw [sub_smul]; abel
      _ = _ := congrArg (·+(f i-r) • N) br.symm
    rw [aeq,heq,shift]
    exact densely _
  · change Fin.append (last (Fin.append (L B) h)) (first (Fin.append (L B) h))=_
    rw [snd,fst]

end DimensionGrowth
