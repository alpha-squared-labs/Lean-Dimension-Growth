/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.RankSupport.FiniteFibres.GeometricRankRealization

public import DimensionGrowth.Proofs.Fourier.GeometricModels.AffineSpaces.FourierAffineLinearRankStrata
public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierCubeModification
public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FourierOrdinarySupport
import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.GeometricAffineBinarySupport

/-! On the geometric realization, top-degree nonvanishing detects a constant
phase on a maximal component. Both fibrewise inequalities in `Claim.fourierSupport` follow
without a hypothesis on the perverse heart or on the rank stratification. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
namespace DimensionGrowth
open scoped EtaleCompactSections.BoundaryCoefficients
open EllipticArtinSchreier

/-- For sufficiently large residue characteristic in each bounded family,
a nonzero top stalk of the untwisted phase detects a top component on which
the phase at that very frequency is constant. -/
theorem geometricRanks_untwistedTopComponents (base : EtaleData) (ι : Coeff →+* ℂ) :
    TopPhaseComponentInput (base.withGeometricRanks ι) false := by
  apply geometricRanks_topPhaseComponents_of_higherTop base ι
  intro k _ _ p n m b e T size z w ψ nt unit dim high off
  have odd : ringChar k≠2 := ne_of_gt ((le_max_left 2 _).trans_lt high)
  let : NeZero (2 : Alg k) := ⟨by simpa only [map_ofNat] using
    (map_ne_zero (algebraMap k (Alg k))).mpr (Ring.two_ne_zero odd)⟩
  apply T.geometricRanks_higherTop_of_affineBinaryBound size z w base ι ψ nt unit dim high off
    (fun _ ↦ fourierGeometricAffineSpace_binaryBound (Alg k) (e+1))
  apply (fourierFiniteEtaleAffineTrace_iff_binaryBound (e+2)).mpr
  apply (fourierFiniteEtaleBinary_iff_properOrdinary (K:=Alg k) (e+1)).mpr
  intro X _ f _ d
  obtain ⟨top⟩ := fourierProper_top_of_cubeModification (fourierCubeModification_exists (Alg k)) f (e+1) d
  exact ⟨Finite.of_injective top top.injective,(Nat.card_congr top.toEquiv).trans_le (by simp)⟩

/-- Both inequalities on the support inside each original frequency space,
including the span bound in degree twice the dimension. -/
theorem geometricRanks_untwistedDegreeBounds (base : EtaleData) (ι : Coeff →+* ℂ) (b : ℕ) :
    ∃ p₀ : ℕ, ∀ (k : Type) [Field k] [Fintype k], p₀<ringChar k →
      ∀ (p n m : ℕ) (T : Twists k p n m) (ψ : AddChar k ℂ), ψ≠1 → T.size b →
      T.unit=1 → T.finiteFibres → ∀ z (e i : ℕ), affineDim (T.domain z)=e →
      let S := {w | (base.withGeometricRanks ι).rank T.family ψ (Fin.append z w) i≠0}
      codimAtLeast S (i-e) ∧ (i=2*e → ∀ a : ℕ, (∀ C, topComponent (T.domain z) C e →
        a≤Module.finrank (Alg k) (Submodule.span (Alg k)
          {u | ∃ x∈C, ∃ y∈C, u=T.D z x-T.D z y})) → codimAtLeast S a) := by
  obtain ⟨p₁,top⟩ := geometricRanks_untwistedTopComponents base ι b
  refine ⟨max 2 p₁,?_⟩
  intro k _ _ large p n m T ψ nt size unit fib z e i dim
  refine ⟨T.weightedDomain_rankCodimension size z base ι ψ (by omega) nt fib e i dim,?_⟩
  rintro rfl a span
  exact fourier_topSupport_codim (T.domain z) dim
    (fun x ↦ eval (Fin.append z x) (geometric T.phase)) (T.D z) _
    (top k (by omega) p n m T ψ nt size (fun _ ↦ unit) fib z e dim) span

/-- The remaining `Claim.fourierSupport` condition on the exact reference rank in the original
parameter-frequency coordinates. The characteristic cutoff is uniform in the
family, degree and fibre dimension. -/
def untwistedJointRankComplexity (H : EtaleData) : Prop :=
  ∀ b : ℕ, ∃ D p₀ : ℕ, ∀ (k : Type) [Field k] [Fintype k], p₀<ringChar k →
    ∀ (p n m : ℕ) (T : Twists k p n m) (ψ : AddChar k ℂ), ψ≠1 → T.size b →
    T.unit=1 → T.finiteFibres → ∀ e i : ℕ,
    complexity (joint fun z ↦ {w | affineDim (T.domain z)=e ∧ H.rank T.family ψ (Fin.append z w) i≠0}) D

/-- The Fourier rank support assertion is equivalent to uniform joint complexity. Its ordinary
degree inequality and its sharper top-degree span inequality hold unconditionally. -/
theorem geometricRanks_fourierSupport_iff_jointComplexity (base : EtaleData) (ι : Coeff →+* ℂ) :
    Claim.fourierSupport (base.withGeometricRanks ι) ↔ untwistedJointRankComplexity (base.withGeometricRanks ι) := by
  constructor
  · intro support b
    obtain ⟨d,p₀,rows⟩ := support b
    exact ⟨d,p₀,fun k _ _ large p n m T ψ nt size unit fib e i ↦
      (rows k large p n m T ψ nt size (fun _ ↦ unit) fib e i).1⟩
  · intro comp b
    obtain ⟨d,p₀,complex⟩ := comp b
    obtain ⟨p₁,bounds⟩ := geometricRanks_untwistedDegreeBounds base ι b
    refine ⟨d,max p₀ p₁,?_⟩
    intro k _ _ large p n m T ψ nt size unit fib e i
    exact ⟨complex k (by omega) p n m T ψ nt size (unit rfl) fib e i,
      fun z dim ↦ bounds k (by omega) p n m T ψ nt size (unit rfl) fib z e i dim⟩

/-- Fourier rank support in every degree when every parameter-frequency fibre on affine space has
affine-linear phase. The constants depend only on the original complexity budget. The slope may
vary jointly with the parameter and the frequency. -/
theorem geometricRanks_affineLinearFourierSupport (base : EtaleData) (ι : Coeff →+* ℂ) (b : ℕ) :
    ∃ D p₀ : ℕ, ∀ (k : Type) [Field k] [Fintype k], p₀<ringChar k →
    ∀ (p n m : ℕ) (T : Twists k p n m) (ψ : AddChar k ℂ), ψ≠1 → T.size b → T.unit=1 → T.finiteFibres →
    ∀ (s : Vec (Alg k) (p+m) → Vec (Alg k) n) (c : Vec (Alg k) (p+m) → Alg k),
    (∀ z,T.domain z=Set.univ) → (∀ z x,T.family.value z x=dot x (s z)+c z) → ∀ e i : ℕ,
    let S := fun z ↦ {w | (base.withGeometricRanks ι).rank T.family ψ (Fin.append z w) i≠0}
    complexity (joint fun z ↦ {w | affineDim (T.domain z)=e ∧ w∈S z}) D ∧
    ∀ z, affineDim (T.domain z)=e → codimAtLeast (S z) (i-e) ∧ (i=2*e → ∀ a : ℕ,
      (∀ C, topComponent (T.domain z) C e → a≤Module.finrank (Alg k) (Submodule.span (Alg k)
        {u | ∃ x∈C, ∃ y∈C, u=T.D z x-T.D z y})) → codimAtLeast (S z) a) := by
  classical
  obtain ⟨B,strata⟩ := Fourier.geometricRanks_uniformAffineLinearStrata base ι b
  obtain ⟨p₀,bounds⟩ := geometricRanks_untwistedDegreeBounds base ι b
  refine ⟨max b B,max 2 p₀,?_⟩
  intro k _ _ large p n m T ψ nt size unit fib s c full linear e i S
  refine ⟨?_,fun z dim ↦ bounds k (by omega) p n m T ψ nt size unit fib z e i dim⟩
  obtain ⟨zero,_,ranks⟩ := strata k (p+m) n T.family (by omega) size.2.2.2.1 s c
    (fun z ↦ full (front z)) linear (fun z x ↦ by simp [Twists.family,unit,geometric])
  have split (x : Vec (Alg k) (p+m)) : Fin.append (front x) (back x)=x := by
    funext j
    cases j using Fin.addCases <;> simp [front,back]
  let L := joint fun z ↦ {w | affineDim (T.domain z)=e ∧ w∈S z}
  have mem (x : Vec (Alg k) (p+m)) : x∈L ↔ n=e ∧ s x=0 ∧ i=2*n := by
    change affineDim (T.domain (front x))=e ∧
      (base.withGeometricRanks ι).rank T.family ψ (Fin.append (front x) (back x)) i≠0 ↔ _
    rw [full,affineDim_univ,split,ranks x ψ nt i]
    simp
  by_cases wide : n=e ∧ i=2*n
  · have eq : L={x | s x=0} := Set.ext fun x ↦ (mem x).trans (by simp [wide.1,wide.2])
    change complexity L _
    rw [eq]
    exact zero.enlarge (le_max_right ..)
  · have eq : L=∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
      wide ⟨((mem x).mp hx).1,((mem x).mp hx).2.2⟩
    change complexity L _
    rw [eq]
    have arity := size.2.2.2.1.1.1
    exact ⟨by omega,[],by simp,by simp,by simp⟩

/-- Joint rank complexity is equivalent to `Claim.fourierSupport` for the reference étale
realization. -/
theorem referenceEtale_fourierSupport_iff_jointComplexity :
    Claim.fourierSupport referenceEtale ↔ untwistedJointRankComplexity referenceEtale :=
  geometricRanks_fourierSupport_iff_jointComplexity referenceEtaleSeed geometricCoefficientEmbedding

end DimensionGrowth
