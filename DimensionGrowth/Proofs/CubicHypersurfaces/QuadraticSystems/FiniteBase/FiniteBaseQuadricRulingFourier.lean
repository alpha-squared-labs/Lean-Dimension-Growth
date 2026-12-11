/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseQuadricRulingOrdinary
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.QuaternaryFiniteFourierSupport
import all DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreNonoppositeLayers
import all DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreTopSupportGeometry
import all DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.GeometricTwistSupport
import all DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Specialization.GeometricTwistParameters

/-! Degree five and degree six on a three-dimensional finite-base
quadratic-cone fibre, for a single original character and moving
geometric normal forms. These are the two- and four-condition Fourier
savings in the independent ruling of the count for four normal variables with finite projective base. -/
@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth.FiniteBaseQuadricRuling
open QuaternaryFiniteTwists
variable {K : Type} [Field K] [IsAlgClosed K] [NeZero (2:K)] {M : NormalForms K 4 4}

private theorem topJoint (B : SquareBlock M) (finite : M.base.Finite) (S : Vec K 8 → Set (Vec K 8))
    {b : ℕ} (cx : complexity (joint S) b)
    (grade : ∀ z,(S z).Nonempty → affineDim (twoEndpointFiber M (front (n:=4) z) (back (m:=4) z))=3)
    (ordinary : ∀ z,(S z).Nonempty → codimAtLeast (S z) 3)
    (full : ∀ z,(S z).Nonempty → (∀ C,topComponent (twoEndpointFiber M (front (n:=4) z) (back (m:=4) z)) C 3 →
      4≤finrank K (outputDirections (segreEndpointCoefficients M (front (n:=4) z)) C)) → codimAtLeast (S z) 4) :
    codimAtLeast (joint S) 6 := by
  let A := largeFibreLocus (m:=8) (n:=8) (joint S) 4
  have read (y : Vec K 8) : y∈A ↔ ¬dimAtMost (S y) (4:ℕ) := by
    have eq : {w | Fin.append y w∈joint S}=S y := by ext w;simp [joint,-Fin.natAdd_eq_addNat]
    change (¬dimAtMost _ (4:ℕ)) ↔ _
    rw [eq]
  obtain ⟨_,size⟩ := largeFibreLocus_complexity 8 8 b 4
  have sc := size K _ cx
  obtain ⟨_,cc⟩ := constructibleComplement_bound 8 _
  have first := segreJointCut (a:=6) (d:=4) S cx Aᶜ _ (cc K A sc) (segreDim_of_codim (B.large_codim finite))
    (fun y hit _ ↦ (grade y hit).ge) (fun y _ out ↦ by_contra fun h ↦ out ((read y).mpr h))
  have second := segreJointCut (a:=5) (d:=5) S cx A _ sc (segreDim_of_codim (B.deficient_codim finite))
    (fun y hit inside ↦ by
      refine ⟨grade y hit,?_⟩
      by_contra! all
      apply (read y).mp inside
      exact segreDim_of_codim (full y hit all))
    (fun y hit _ ↦ segreDim_of_codim (ordinary y hit))
  refine Or.inr ⟨by decide,affineDim_le_of_dimAtMost (d:=10) (dimAtMost_subset ?_ (dimAtMost_union first second))⟩
  intro z hz
  by_cases h : front (n:=8) z∈A
  · exact Or.inr ⟨hz,h⟩
  · exact Or.inl ⟨hz,h⟩

def threefoldSupport (H : EtaleData) {k : Type} [Field k] [Fintype k] (M : NormalForms (Alg k) 4 4)
    (ψ : AddChar k ℂ) (i : ℕ) (z : Vec (Alg k) 8) : Set (Vec (Alg k) 8) :=
  {w | affineDim (twoEndpointFiber M (front (n:=4) z) (back (m:=4) z))=3 ∧ H.rank (quaternaryFiniteOpenPhase M z w) ψ 0 i≠0}

/-- In the original sixteen variables, degree five has codimension
four and degree six has codimension six on the entire threefold stratum.
The discarded simultaneous-zero and one-zero outputs lie outside this open phase. -/
theorem threefold_fourierSupports (H : EtaleData) (fourier : Claim.fourierSupport H) (fibre : GeometricFibreRanks H) :
    ∃ b p₀ : ℕ,∀ (k : Type) [Field k] [Fintype k],p₀<ringChar k →
      ∀ (M : NormalForms (Alg k) 4 4),M.base.Finite → M.hasBinarySquareOutputs →
      ∀ (ψ : AddChar k ℂ),ψ≠1 → ∀ i : ℕ,i=5 ∨ i=6 →
        complexity (joint (threefoldSupport H M ψ i)) b ∧
          codimAtLeast (joint (threefoldSupport H M ψ i)) (2*(i-3)) := by
  obtain ⟨a,size⟩ := family_size 4
  obtain ⟨b,p,bounds⟩ := Twists.geometricTwist_support H fourier fibre (Parameters 4) 6 8 a 4
  refine ⟨(4*16+(8+8))+b,max 2 p,?_⟩
  intro k _ _ high M finite square ψ nt i cases
  have odd : ringChar k≠2 := by omega
  let : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap k (Alg k))).mpr (Ring.two_ne_zero odd)⟩
  obtain ⟨B⟩ := squareBlock_exists square
  obtain ⟨c,read⟩ := quadraticParameters M
  let U := family k 4
  let Q := rename (Twists.dropCoefficients (4*16) 8 6) (twoEndpointResidualPolynomial M)
  obtain ⟨cx,localBound⟩ := bounds k (by omega) U ψ nt (size k) (finiteFibres k 4) Q
    ((totalDegree_rename_le ..).trans (twoEndpointPolynomial_degrees M).1) 3 i
  have dom (z) : U.domain (Fin.append c z)=twoEndpointFiber M (front (n:=4) z) (back (m:=4) z) := (frozen M c read z).1
  have phase (z w) : U.geometricTwist Q (Fin.append c z) w=quaternaryFiniteOpenPhase M z w := by
    unfold Twists.geometricTwist quaternaryFiniteOpenPhase
    rw [Phase.mk.injEq]
    refine ⟨funext fun _ ↦ dom z,funext fun _ ↦ funext fun q ↦ ?_,rfl⟩
    simp only [Q,eval_rename,Twists.dropCoefficients_read,U,(frozen M c read z).2]
  let S := threefoldSupport H M ψ i
  have comp : complexity (joint S) ((4*16+(8+8))+b) := by
    change complexity (joint fun z : Vec (Alg k) (4+4) ↦ {w | affineDim (twoEndpointFiber M (front z) (back z))=3 ∧ H.rank (quaternaryFiniteOpenPhase M z w) ψ 0 i≠0}) _
    simpa only [dom,phase,Set.mem_ofPred_eq,Nat.cast_ofNat] using
      Twists.joint_slice_complexity (p:=8) (m:=8) _ cx c
  have grade (z) (hit : (S z).Nonempty) : affineDim (twoEndpointFiber M (front (n:=4) z) (back (m:=4) z))=3 := hit.choose_spec.1
  have eq (z) (hit : (S z).Nonempty) : S z={w | H.rank (U.geometricTwist Q (Fin.append c z) w) ψ 0 i≠0} := by
    ext w
    simp only [phase,S,threefoldSupport,Set.mem_ofPred_eq,grade z hit,true_and]
  have use (z) (hit : (S z).Nonempty) := localBound (Fin.append c z) (by rw [dom];exact grade z hit)
  have cost (z) (hit : (S z).Nonempty) : codimAtLeast (S z) (i-3) := (eq z hit).symm ▸ (use z hit).1
  refine ⟨comp,?_⟩
  rcases cases with rfl|rfl
  · exact segreJointCost _ (B.large_codim finite) (by decide) (by decide : 2≤8) S comp (fun z h ↦ (grade z h).ge) cost
  apply topJoint B finite S comp grade cost
  intro z hit all
  rw [eq z hit]
  apply (use z hit).2 rfl 4
  intro C top
  change 4≤finrank (Alg k) (outputDirections (U.D (Fin.append c z)) C)
  rw [show U.D (Fin.append c z)=segreEndpointCoefficients M (front (n:=4) z) from funext ((frozen M c read z).2)]
  exact all C (dom z ▸ top)

end DimensionGrowth.FiniteBaseQuadricRuling
