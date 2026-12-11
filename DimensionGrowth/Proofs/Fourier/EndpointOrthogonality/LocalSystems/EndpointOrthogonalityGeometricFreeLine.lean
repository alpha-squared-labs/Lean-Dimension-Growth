/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.EndpointScalarNormalForm
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierParameterLocalization
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierEtaleSheaf

/-! The nonzero-coefficient `Claim.nonsplitOrthogonality` fibre contains a full free affine coordinate
equal to the original phase. Its nonzero slope and the residual constant
are computed before any possible descent of the frame. -/

@[expose] public noncomputable section
open Module Matrix
namespace DimensionGrowth.Endpoint
variable {k : Type} [Field k] {n f t : ℕ} (E : Endpoint k n f t)

/-- On the actual mask, outside the reduced incidence, the original phase
is the new affine-line coordinate along a single free direction. The
same direction works for every parallel line in this fibre. -/
theorem offIncidence_freeLine (h l : Vec k n) (pair : Bool) (z : Vec (Alg k) (t+2))
    (mask : E.scalarLift 0 z∈(E.originalScalarPhase h l pair).domain 0)
    (off : z∉(E.reduced h l pair).domain 0) :
    ∃ (i : Fin f) (c : (Alg k)ˣ),∀ a : Vec (Alg k) f,
      ∃ d : Alg k,∀ s : Alg k,
        E.scalarLift (a+Pi.single i s) z∈(E.originalScalarPhase h l pair).domain 0 ∧
        (E.originalScalarPhase h l pair).value 0 (E.scalarLift (a+Pi.single i s) z)=(c:Alg k)*s+d := by
  let v := E.freeCoefficient h l z
  have nz : v≠0 := fun eq ↦ off ((E.reduced_domain_coefficient h l pair z).mpr ⟨mask,eq⟩)
  obtain ⟨i,ni⟩ : ∃i,v i≠0 := by by_contra! zero;exact nz (funext zero)
  refine ⟨i,Units.mk0 (v i) ni,fun a ↦ ⟨dot a v+(E.reduced h l pair).value 0 z,fun s ↦ ⟨?_,?_⟩⟩⟩
  · exact (E.scalarLift_domain h l pair _ z).mpr ((E.scalarLift_domain h l pair 0 z).mp mask)
  · rw [E.scalarLift_value]
    change (a+Pi.single i s) ⬝ᵥ v+_ = (v i)*s+_
    rw [add_dotProduct,single_dotProduct]
    change a ⬝ᵥ v + s * v i + _ = v i * s + (a ⬝ᵥ v + _)
    ring

/-- On the reduced incidence, the same lifted points fill the whole
free space and carry the pullback of the residual phase. -/
theorem onIncidence_freeFibre (h l : Vec k n) (pair : Bool) (z : Vec (Alg k) (t+2))
    (on : z∈(E.reduced h l pair).domain 0) (a : Vec (Alg k) f) :
    E.scalarLift a z∈(E.originalScalarPhase h l pair).domain 0 ∧
      (E.originalScalarPhase h l pair).value 0 (E.scalarLift a z)=(E.reduced h l pair).value 0 z := by
  obtain ⟨mask,zero⟩ := (E.reduced_domain_coefficient h l pair z).mp on
  refine ⟨(E.scalarLift_domain h l pair _ z).mpr ((E.scalarLift_domain h l pair 0 z).mp mask),?_⟩
  rw [E.scalarLift_value,zero]
  simp [dot]

end DimensionGrowth.Endpoint

namespace DimensionGrowth.ArtinSchreierTwist
open Polynomial
variable {K : Type} [CommRing K]

/-- The coordinate change which uses a nonconstant linear phase as the
actual coordinate on the affine line. -/
def endpointAffineParameter (c : Kˣ) (d : K) : K[X] ≃ₐ[K] K[X] := by
  let f : K[X] →ₐ[K] K[X] := Polynomial.aeval (C (c:K)*X+C d)
  let g : K[X] →ₐ[K] K[X] := Polynomial.aeval (C (↑c⁻¹:K)*(X-C d))
  have fg : f.comp g=AlgHom.id K K[X] := by
    ext
    simp [f,g,←mul_assoc,←Polynomial.C_mul]
  have gf : g.comp f=AlgHom.id K K[X] := by
    ext
    simp [f,g,←mul_assoc,←Polynomial.C_mul]
  exact AlgEquiv.ofAlgHom f g fg gf

theorem endpointAffineParameter_X (c : Kˣ) (d : K) :
    endpointAffineParameter c d X=C (c:K)*X+C d := Polynomial.aeval_X _

/-- On each nonzero-coefficient line, the actual Artin–Schreier cover
after this coordinate change is the cover with parameter X; the
isomorphism sends the distinguished root to the distinguished root. -/
theorem endpointAffineParameter_cover (k : Type) [Field k] [Fintype k] (c : Kˣ) (d : K) :
    ∃ e : Cover k (X : K[X]) ≃+* Cover k (C (c:K)*X+C d),
      (∀ a : K[X],e (AdjoinRoot.of (equation k X) a) =
        AdjoinRoot.of (equation k (C (c:K)*X+C d)) (endpointAffineParameter c d a)) ∧
      e (generator k X)=generator k (C (c:K)*X+C d) := by
  let θ := (endpointAffineParameter c d).toRingEquiv
  have eq : Polynomial.map θ.toRingHom (equation k (X : K[X])) = equation k (C (c:K)*X+C d) := by
    simp [equation,θ,endpointAffineParameter_X]
  have ass : Associated (Polynomial.map θ.toRingHom (equation k (X:K[X]))) (equation k (C (c:K)*X+C d)) := eq ▸ Associated.refl _
  refine ⟨AdjoinRoot.mapRingEquiv θ _ _ ass,?_,?_⟩
  · intro a
    exact AdjoinRoot.map_of θ.toRingHom (equation k (X:K[X])) (equation k (C (c:K)*X+C d))
      ass.symm.dvd a
  · exact AdjoinRoot.map_root θ.toRingHom (equation k (X:K[X])) (equation k (C (c:K)*X+C d)) ass.symm.dvd

/-- Root-preserving normalization commutes with each translation of the
Artin–Schreier torsor over the constant field of the original character. -/
theorem endpointAffineParameter_coverDeck (k : Type) [Field k] [Fintype k] [Algebra k K]
    (c : Kˣ) (d : K) (e : Cover k (X : K[X]) ≃+* Cover k (C (c:K)*X+C d))
    (base : ∀ a : K[X], e (AdjoinRoot.of (equation k X) a)=
      AdjoinRoot.of (equation k (C (c:K)*X+C d)) (endpointAffineParameter c d a))
    (root : e (generator k X)=generator k (C (c:K)*X+C d)) (s : k) :
    e.toRingHom.comp (deck k X s).val=(deck k (C (c:K)*X+C d) s).val.comp e.toRingHom := by
  let r := C (c:K)*X+C d
  let π := AdjoinRoot.of (equation k (X:K[X]))
  let π' := AdjoinRoot.of (equation k r)
  apply AdjoinRoot.ringHom_ext
  · apply RingHom.ext
    intro p
    change e ((deck k X s).val (π p))=(deck k r s).val (e (π p))
    have left : (deck k X s).val (π p)=π p := DFunLike.congr_fun (deck k X s).property p
    have right (a) : (deck k r s).val (π' a)=π' a := DFunLike.congr_fun (deck k r s).property a
    rw [left,base]
    exact (right _).symm
  · change e ((deck k X s).val (generator k X))=(deck k r s).val (e (generator k X))
    rw [root,deck_generator,deck_generator,map_add,root]
    apply congrArg (_+·)
    change e (π (C (algebraMap k K s)))=π' (C (algebraMap k K s))
    rw [base]
    exact congrArg π' ((endpointAffineParameter c d).commutes _)

end DimensionGrowth.ArtinSchreierTwist
