/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Statements.Sources
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointPlaneFrame
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.SpanCoordinates
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.DivisorialCubicSections
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Field

/-! In the Del Pezzo--Bertini alternatives, a Veronese cone has ambient
codimension at least three and a single homogeneous quadratic equation
has codimension at most one. This distinguishes the cubic scroll in
codimension two directly in the project's affine representative sets. -/

@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

/-- In the original definition of a Veronese cone, the last six coordinates
are quadratic monomials in three parameters and the vertex coordinates
are free. A linear change of the ambient space preserves the bound. -/
theorem veroneseCone_codimension [Infinite k] {S : Set (Vec k n)} (veronese : veroneseCone S) :
    codimAtLeast S 3 := by
  obtain ⟨v,L,chart⟩ := veronese
  let E := (splitEndpointCoordinates k v 6).trans L.symm
  have ambient : v+6=n := by simpa only [finrank_fin_fun] using E.finrank_eq
  let A (i : Fin 3) : Poly k (v+3) := X (i.natAdd v)
  let P : Fin (v+6) → Poly k (v+3) := Fin.append (fun i : Fin v ↦ X (i.castAdd 3))
    ![A 0^2,A 0*A 1,A 0*A 2,A 1^2,A 1*A 2,A 2^2]
  let T := parametrizedImage (Set.univ : Set (Vec k v)) P
  have source (x : Vec k n) (hx : x∈S) : E.symm x∈T := by
    obtain ⟨a,b,c,eq⟩ := (Set.ext_iff.mp chart x).mp hx
    refine ⟨(L x).1,Set.mem_univ _,![a,b,c],?_⟩
    change (fun i ↦ eval (Fin.append (L x).1 ![a,b,c]) (P i))=Fin.append (L x).1 (L x).2
    rw [eq]
    funext i
    cases i using Fin.addCases with
    | left i => simp only [P,Fin.append_left,eval_X]
    | right i =>
      fin_cases i <;> simp [P,A,-Fin.natAdd_eq_addNat]
  have dim := linearImage_dimension_le T S E.symm.toLinearMap E.toLinearMap source (fun x _ ↦ E.apply_symm_apply x)
  refine Or.inr ⟨by omega,dim.trans ?_⟩
  apply (parametrizedImage_dimension (Set.univ : Set (Vec k v)) P).trans
  rw [affineDim_univ]
  exact_mod_cast (show v+3≤n-3 by omega)

/-- One homogeneous quadratic equation cuts out a cone of codimension at most one. -/
theorem homogeneousQuadric_dimension [IsAlgClosed k] (q : Poly k n) (quad : q.IsHomogeneous 2) :
    (n : WithBot ℕ∞) ≤ affineDim {x | eval x q=0}+1 := by
  let O := vanishingIdeal k ({0} : Set (Vec k n))
  have origin : q∈O := by
    apply (mem_vanishingIdeal_singleton_iff _ _).mpr
    change eval 0 q=0
    rw [eval_zero]
    exact quad.coeff_eq_zero (d:=0) (by simp)
  obtain ⟨P,pr,_,cut,lower⟩ := successiveCuts_dimension O [q] (by simpa using origin)
    ⊥ (inferInstance : (⊥ : Ideal (Poly k n)).IsPrime) bot_le
  have : P.IsPrime := pr
  have sub : zeroLocus k P ⊆ {x | eval x q=0} := fun _ hx ↦ hx _ (cut _ List.mem_cons_self)
  have dim := affineDim_mono sub
  change ringKrullDim (_ ⧸ vanishingIdeal k (zeroLocus k P))≤_ at dim
  rw [IsPrime.vanishingIdeal_zeroLocus] at dim
  rw [ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _),
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,ringKrullDim_eq_zero_of_field,
    zero_add,Nat.card_fin,List.length_singleton,Nat.cast_one] at lower
  exact lower.trans (add_le_add_left dim 1)

/-- A spanning irreducible closed cubic cone in codimension two is a
scroll under the minimal-degree theorem. Its affine dimension excludes
each of the other three alternatives separately. -/
theorem spanningCodimTwoCubic_scroll [IsAlgClosed k] [CharZero k] (minimal : Claim.minimalDegree)
    {S : Set (Vec k n)} (hn : 3≤n) (cone : closedCone S) (prime : (vanishingIdeal k S).IsPrime)
    (span : Submodule.span k S=⊤) (dim : affineDim S=↑(n-2)) (degree : coneDegree S (n-3) 3) :
    scroll S := by
  rcases minimal k n (n-3) 3 S cone prime span degree (by omega) with all | ⟨q,quad,hyp⟩ | ss | veronese
  · rw [all,affineDim_univ] at dim
    have impossible : n=n-2 := by exact_mod_cast dim
    omega
  · have lower := homogeneousQuadric_dimension q quad
    rw [←hyp,dim] at lower
    have impossible : n≤n-2+1 := by exact_mod_cast lower
    omega
  · exact ss
  · rcases veroneseCone_codimension veronese with empty | ⟨_,low⟩
    · have notEmpty : S≠∅ := fun eq ↦ prime.ne_top (by rw [eq,vanishingIdeal_empty])
      exact (notEmpty empty).elim
    rw [dim] at low
    have impossible : n-2≤n-3 := by exact_mod_cast low
    omega

end DimensionGrowth
