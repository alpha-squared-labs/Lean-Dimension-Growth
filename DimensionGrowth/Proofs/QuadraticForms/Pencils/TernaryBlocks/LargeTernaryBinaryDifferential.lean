/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseHessianRank
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreBinaryFibres
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeHessianPairs

/-! The binary quadratic output in the count for a large ternary quadratic block can have a common
projective zero. Its nonzero fibres are finite. Polarizing the
equal-output pairs controls every derivative rank in odd characteristic. -/
public noncomputable section
open MvPolynomial Matrix Module
namespace DimensionGrowth
variable {k : Type} [Field k] [IsAlgClosed k] [NeZero (2:k)]

private theorem binaryPairJacobian (M : NormalForms k 2 2) (g : ℕ) :
    dimAtMost {p : Vec k 2 | (jacobian M.outputs p).rank≤g} g := by
  let Z := M.fiber 0
  let chart : Chart k 2 := ⟨List.ofFn M.outputs,[]⟩
  have eq : chart.carrier=Z := by
    ext x
    simp [chart,Z,Chart.carrier,NormalForms.fiber,NormalForms.mapValue,funext_iff]
  obtain ⟨b,bc⟩ := chart.exists_bound
  have cz : complexity Z (2+b+1) := eq ▸ Chart.complexity_carrier bc
  obtain ⟨_,compl⟩ := constructibleComplement_bound 2 (2+b+1)
  have small : dimAtMost Z 1 := by
    apply dimAtMost_subset _ (hypersurface_dimAtMost (M.independent.ne_zero 0))
    intro x zero
    exact congrFun (show M.mapValue x=0 from zero) 0
  have span : 2≤finrank k (Submodule.span k (Set.range M.outputs)) := by
    simpa only [Fintype.card_fin,Set.finrank] using
      (linearIndependent_iff_card_eq_finrank_span.mp M.independent).le
  have openBound : dimAtMost Zᶜ 2 := dimAtMost_of_affineDim_le _
    ((affineDim_mono (Set.subset_univ _)).trans_eq (affineDim_univ _))
  have overOpen := M.equalPairs_over Zᶜ (compl k _ cz) openBound (d:=0) (fun x hx ↦ by
    apply dimAtMost_zero_of_finite
    apply (quadricZeroCentre_nonzeroBinaryFibre M.outputs M.quadratic span (M.mapValue x) hx).1.subset
    intro v hv i
    exact congrFun hv i)
  have overZero := M.equalPairs_over Z cz small (d:=1) (fun x hx ↦ by
    rw [show M.mapValue x=0 from hx]
    exact small)
  have pairs : dimAtMost {z : Vec k (2+2) | M.mapValue (front z)=M.mapValue (back z)} 2 := by
    apply dimAtMost_subset _ (dimAtMost_union overOpen overZero)
    intro z hz
    by_cases zero : front (n:=2) z∈Z
    · exact Or.inr ⟨hz,zero⟩
    · exact Or.inl ⟨hz,zero⟩
  let J := splitEndpointCoordinates k 2 2
  let S := (J.trans (NormalForms.chordEquiv k 2)).trans J.symm
  apply M.jacobianRank_dimension_of_kernelPairs _ g
  refine (linearImage_dimension_le _ _ S.toLinearMap S.symm.toLinearMap ?_ (fun z _ ↦ S.symm_apply_apply z)).trans
    (affineDim_le_of_dimAtMost pairs)
  intro z hz
  let p : Vec k 2 := front z
  let u : Vec k 2 := back z
  change M.mapValue (front (Fin.append (p+u) (p-u)))=M.mapValue (back (Fin.append (p+u) (p-u)))
  rw [show front (Fin.append (p+u) (p-u))=p+u from funext (Fin.append_left _ _),
    show back (Fin.append (p+u) (p-u))=p-u from funext (Fin.append_right _ _)]
  have chord := M.quadraticValue_chord p u
  rwa [show jacobian M.outputs p *ᵥ u=0 from hz,smul_zero,sub_eq_zero] at chord

/-- Two independent binary outputs already force the rank-one
differential locus to have dimension at most one, including when
all outputs have a common zero line. At a nonzero displacement
at least one binary differential is nonzero. -/
theorem largeTernary_binaryDifferential {m : ℕ} (Q : Fin m → Poly k 2)
    (hom : ∀ i,(Q i).IsHomogeneous 2) (rank : 2≤finrank k (Submodule.span k (Set.range Q))) :
    (∀ g : ℕ,dimAtMost {p : Vec k 2 | (jacobian Q p).rank≤g} g) ∧
    ∀ p : Vec k 2,p≠0 → jacobian Q p≠0 := by
  classical
  obtain ⟨I,idx,inj,span,ind⟩ := exists_linearIndependent' k Q
  let : Finite I := Finite.of_injective idx inj
  let := Fintype.ofFinite I
  have card : 2≤Fintype.card I := by
    rw [linearIndependent_iff_card_eq_finrank_span.mp ind,Set.finrank,span]
    exact rank
  let keep := (Fin.castLEEmb card).trans (Fintype.equivFin I).symm.toEmbedding
  let M : NormalForms k 2 2 := ⟨Q ∘ idx ∘ keep,fun i ↦ hom _,ind.comp keep keep.injective,0,isHomogeneous_zero ..⟩
  have bound (g : ℕ) : dimAtMost {p : Vec k 2 | (jacobian Q p).rank≤g} g := by
    apply dimAtMost_subset _ (binaryPairJacobian M g)
    intro p low
    exact ((jacobian Q p).rank_submatrix_le (idx ∘ keep) id).trans low
  refine ⟨bound,?_⟩
  intro p np zero
  have incl : (k ∙ p : Set (Vec k 2)) ⊆ {x | (jacobian Q x).rank≤0} := by
    intro x hx
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hx
    have same : jacobian Q (c • p)=c • jacobian Q p := by
      ext i j
      have dh : (pderiv j (Q i)).IsHomogeneous 1 := (hom i).pderiv
      simpa [jacobian,smul_eq_mul] using dh.eval_smul c p
    simp [same,zero]
  have dim := (affineDim_mono incl).trans (affineDim_le_of_dimAtMost (d:=0) (bound 0))
  rw [subspace_affineDim,finrank_span_singleton np] at dim
  exact (by norm_num : ¬((1:ℕ) : WithBot ℕ∞)≤((0:ℕ):WithBot ℕ∞)) dim

end DimensionGrowth
