/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.LineAndPointBase.LinePointContractedOpen
public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FourOutputs.PlaneConicFourRegularCentre
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents

/-! At a centre off the contracted plane, infinite fibres can occur
only on the second deleted hyperplane. Its equation has a square among
the projected quadrics. The actual first endpoint excludes that plane. -/
public noncomputable section
open Module Matrix MvPolynomial Submodule
namespace DimensionGrowth.LinePoint
open PlaneConicFour
variable {k : Type} [Field k]

/-- The square equation on the source descends to a linear functional
on the four outputs, even if their given basis contains no pure square. -/
theorem contractedExteriorSquare (v : Vec k 3) (N : Matrix (Fin 4) (Fin 5) k)
    (sur : Function.Surjective N.mulVecLin) (p : Vec k 4)
    (ker : N.mulVecLin.ker=k ∙ planeConicFiveValues (vecMulVec v v) p) :
    ∃ L : Vec k 4 →ₗ[k] k,∀ z : Vec k 4,
      L (N*ᵥplaneConicFiveValues (vecMulVec v v) z)=(p 0*(v ⬝ᵥ Fin.tail z)-z 0*(v ⬝ᵥ Fin.tail p))^2 := by
  let A := vecMulVec v v
  let d := planeConicFiveValues A p
  let g := relationPolar A d
  obtain ⟨R,right⟩ := N.mulVecLin.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr sur)
  have ann (q : Vec k 5) (hq : q∈N.mulVecLin.ker) : g q=0 := by
    rw [ker] at hq
    obtain ⟨a,eq⟩ := mem_span_singleton.mp hq
    rw [←eq,map_smul]
    change a*(relationPolar A d d)=0
    rw [completeRelation_polar_self,completeRelation_image,mul_zero,mul_zero]
  refine ⟨g.comp R,fun z ↦ ?_⟩
  let q := planeConicFiveValues A z
  have eq : g (R (N.mulVecLin q))=g q := sub_eq_zero.mp (by
    rw [←map_sub]
    apply ann
    change N.mulVecLin (R (N.mulVecLin q)-q)=0
    rw [map_sub,show N.mulVecLin (R (N.mulVecLin q))=N.mulVecLin q from LinearMap.congr_fun right _,sub_self])
  change g (R (N.mulVecLin q))=_
  rw [eq,show g q=relationPolar A d q from rfl,squareRelationPolar]
  change p 0*p 0*(v ⬝ᵥ Fin.tail z)^2+quad A (Fin.tail p)*(z 0)^2-
    2*(v ⬝ᵥ (p 0 • Fin.tail p))*z 0*(v ⬝ᵥ Fin.tail z)=_
  rw [squareQuad,dotProduct_smul,smul_eq_mul]
  ring

variable [IsAlgClosed k]

private theorem finiteCentreDimension (M : NormalForms k 4 4) (p v : Vec k 4)
    (S : Set (Vec k (4+2))) (cx : ∃ b,complexity S b) (actual : S⊆twoEndpointFiber M p v)
    (A : Set (Vec k 4)) (off : ∀ z∈S,(back z 0+back z 1) • front z+back z 1 • p∈A)
    (levels : ∀ w,{x∈A | M.mapValue x=w}.Finite) : dimAtMost S 2 := by
  apply incidence_dimension_over_tail (d:=2) (e:=0) S cx Set.univ
    (Or.inr ⟨2,affineDim_univ 2,le_rfl⟩) (fun _ _ ↦ Set.mem_univ _)
  intro a
  let s := a 0+a 1
  let T (x : Vec k 4) := s • x+a 1 • p
  let w := -((a 0+a 1) • v+(a 0*a 1) • M.mapValue p)
  have tails (x : Vec k 4) : back (Fin.append x a)=a := funext (Fin.append_right x a)
  have heads (x : Vec k 4) : front (Fin.append x a)=x := funext (Fin.append_left x a)
  rcases Set.eq_empty_or_nonempty {x | Fin.append x a∈S} with empty|⟨x₀,hx₀⟩
  · exact Or.inl empty
  have nz : s≠0 := by simpa only [tails] using right_ne_zero_of_mul (actual hx₀).1
  have inj : Function.Injective T := fun _ _ h ↦ (smul_right_injective _ nz) (add_right_cancel h)
  apply dimAtMost_zero_of_finite (((levels w).preimage inj.injOn).subset ?_)
  intro x hx
  have on := off _ hx
  have eq := twoEndpoint_clearedCentre M p v (actual hx)
  exact ⟨by simpa only [heads,tails] using on,by simpa only [heads,tails] using eq⟩

/-- Every constructible part of the retained nonopposite incidence
with first centre coordinate nonzero has dimension at most two. The
second square, when present, is evaluated on the original displacement. -/
theorem contractedRegularDimension (M : NormalForms k 4 4) (J : Vec k 3 →ₗ[k] Vec k 4)
    (R : Submodule k (Vec k 4)) (p v : Vec k 4) (S : Set (Vec k (4+2)))
    (cx : ∃ b,complexity S b) (actual : S⊆twoEndpointFiber M p v)
    (off : ∀ z∈S,(back z 0+back z 1) • front z+back z 1 • p∉J.range)
    (endpoints : ∀ z∈S,front z∉R)
    (finite : ∀ w,{x : Vec k 4 | x∉J.range ∧ x∉R ∧ M.mapValue x=w}.Finite)
    (one : ∀ w : Vec k 4,dimAtMost {x | x∉J.range ∧ M.mapValue x=w} 1)
    (second : R=J.range ∨ ∃ (φ L : Vec k 4 →ₗ[k] k),R=φ.ker ∧ ∀ z,L (M.mapValue z)=(φ z)^2) :
    dimAtMost S 2 := by
  let T (z : Vec k (4+2)) := (back z 0+back z 1) • front z+back z 1 • p
  have bounded (out : ∀ z∈S,T z∉R) : dimAtMost S 2 := by
    apply finiteCentreDimension M p v S cx actual {x | x∉J.range ∧ x∉R} (fun z hz ↦ ⟨off z hz,out z hz⟩)
    intro w
    exact (finite w).subset (fun _ h ↦ ⟨h.1.1,h.1.2,h.2⟩)
  rcases second with rfl|⟨φ,L,rfl,square⟩
  · exact bounded off
  by_cases zero : φ p=0
  · apply bounded
    intro z hz h
    change φ (T z)=0 at h
    have nz : back z 0+back z 1≠0 := right_ne_zero_of_mul (actual hz).1
    simp only [T,map_add,map_smul,zero,smul_eq_mul,mul_zero,add_zero] at h
    exact endpoints z hz ((mul_eq_zero.mp h).resolve_left nz)
  let C := (L.ker : Set (Vec k 4))
  have cone : closedCone C := ⟨subspace_zeroLocus _,fun a _ hx ↦ L.ker.smul_mem a hx⟩
  apply (regularCentreDimensions M J p v S cx actual off C cone one ?_).2 (Or.inr ?_)
  · intro w hw
    apply dimAtMost_zero_of_finite ((finite w).subset ?_)
    rintro x ⟨out,hx⟩
    refine ⟨out,fun h ↦ hw ?_,hx⟩
    change L w=0
    rw [←hx,square,show φ x=0 from h,zero_pow (by decide : 2≠0)]
  · exact fun h ↦ zero (sq_eq_zero_iff.mp ((square p).symm.trans h))

end DimensionGrowth.LinePoint
