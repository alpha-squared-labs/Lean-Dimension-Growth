/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.DeterminantPhases.DeterminantNoncyclicFinite
public import DimensionGrowth.Proofs.ExponentialSums.DeterminantPhases.DeterminantNoncyclicLines
import all DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointPlaneFrame

/-! A whole noncyclic frequency line at invertible displacement lies
on a bounded-complexity support of codimension six in the original
coordinates. Seven geometric samples detect the entire pencil. -/

public noncomputable section
open Matrix Module
namespace DimensionGrowth

theorem determinantNoncyclic_denseGeometry :
    ∃ b, ∀ (k : Type) [Field k] [IsAlgClosed k] [NeZero (2:k)] [NeZero (3:k)]
      (V : Vec k 8 →ₗ[k] Mat k 3) (N : Mat k 3) (L : Mat k 3 →ₗ[k] Vec k 8)
      (R : Vec k 8 →ₗ[k] Mat k 3), Function.Injective V → 2≤N.rank → (∀ h,(N*V h).trace=0) →
      (∀ w,L (R w)=w) → L.ker=k ∙ N → ∃ T : Set (Vec k (8+8)), complexity T b ∧ codimAtLeast T 6 ∧
      ∀ (h : Vec k 8) (A : Mat k 3), (V h).det≠0 →
        (∀ t : k, let J := (A+t • N)*V h; ¬LinearIndependent k (![1,J,J^2] : Fin 3 → Mat k 3)) →
        Fin.append h (L A)∈T := by
  obtain ⟨d,noncyclic⟩ := determinantNoncyclic_productComplexity (8+8)
  let c := (8+8)+3+1
  let s := interBudget (8+8) d 7
  obtain ⟨b,project⟩ := determinantFrame_linearImage (8+8) (8+8) (c+s+c*s)
  refine ⟨b,?_⟩
  intro k _ _ _ _ V N L R inj high orth right kernel
  let first : Vec k (8+8) →ₗ[k] Vec k 8 := LinearMap.pi fun i ↦ LinearMap.proj (i.castAdd 8)
  let last : Vec k (8+8) →ₗ[k] Vec k 8 := LinearMap.pi fun i ↦ LinearMap.proj (i.natAdd 8)
  let A := R.comp first
  let H := V.comp last
  let swap := (splitEndpointCoordinates k 8 8).symm.toLinearMap.comp (last.prod first)
  let good (M : Mat k 3) := LinearIndependent k (![1,M,M^2] : Fin 3 → Mat k 3)
  let f (i : Fin 7) := Infinite.natEmbedding k i.val
  have distinct : Function.Injective f := (Infinite.natEmbedding k).injective.comp Fin.val_injective
  let E (i : Fin 7) := {z | ¬good ((A z+f i • N)*H z)}
  let X := {z | (H z).det≠0} ∩ ⋂ i, E i
  have cx : complexity X (c+s+c*s) := (determinantFrame_invertibleComplexity (8+8) k H).inter
    (complexity_iInter E (fun i ↦ noncyclic k A H (f i • N)))
  have product (A B : Mat k 3) (t : k) : (A+t • N)*B=A*B+t • (N*B) := by simp [add_mul]
  have all (z : Vec k (8+8)) (mem : z∈X) (t : k) : ¬good ((A z+t • N)*H z) := by
    intro one
    have six := determinantNoncyclic_finiteParameters Finset.univ f distinct (A z*H z) (N*H z)
      (fun i _ ↦ (product _ _ (f i)) ▸ Set.mem_iInter.mp mem.2 i) ⟨t,(product _ _ t) ▸ one⟩
    exact (by decide : ¬7≤6) (by simpa only [Finset.card_univ,Fintype.card_fin] using six)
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
    apply incidence_dimension_over_tail (d:=5) (e:=5) X ⟨_,cx⟩ _
      (determinantNoncyclic_leadingDisplacements V inj N high orth)
    · intro z mem
      refine ⟨mem.1,determinantNoncyclic_direction (A z*H z) (N*H z) (fun t ↦ ?_)⟩
      exact (product _ _ t) ▸ all z mem t
    · intro h
      let K := ternaryMatrixFrame k
      let P := K.symm.toLinearMap.comp (LinearMap.mulRight k (V h)⁻¹)
      apply determinantCoset_wholeFibre_dimension L (fun w ↦ ⟨R w,right w⟩) _
        (P '' {M : Mat k 3 | ¬good M}) (determinantNoncyclic_image_dimension P)
      intro B mem
      obtain ⟨t,bt⟩ := rep B
      have mh := all (Fin.append (L B) h) mem t
      rw [aeq,heq,←bt] at mh
      have invert : (V h).det≠0 := (heq (L B) h) ▸ mem.1
      refine ⟨B*V h,mh,?_⟩
      change K.symm (B*V h*(V h)⁻¹)=K.symm B
      rw [Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr invert),mul_one]
  have image := project k X swap cx
  refine ⟨swap '' X,image.1,Or.inr ⟨by decide,affineDim_le_of_dimAtMost (image.2 10 dim)⟩,?_⟩
  intro h B inv dense
  obtain ⟨s,bs⟩ := rep B
  refine ⟨Fin.append (L B) h,⟨?_,Set.mem_iInter.mpr fun i ↦ ?_⟩,?_⟩
  · change (H (Fin.append (L B) h)).det≠0
    rwa [heq]
  · change ¬good ((A (Fin.append (L B) h)+f i • N)*H (Fin.append (L B) h))
    have shift : R (L B)+f i • N=B+(f i-s) • N := calc
      _ = (R (L B)+s • N)+(f i-s) • N := by rw [sub_smul]; abel
      _ = _ := congrArg (·+(f i-s) • N) bs.symm
    rw [aeq,heq,shift]
    exact dense _
  · change Fin.append (last (Fin.append (L B) h)) (first (Fin.append (L B) h))=_
    rw [snd,fst]

end DimensionGrowth
