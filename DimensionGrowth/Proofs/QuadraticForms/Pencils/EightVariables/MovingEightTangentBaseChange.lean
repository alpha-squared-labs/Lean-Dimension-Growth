/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightGroundPencil
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.GoodSurfaceFrames
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointPlaneFrame
import Mathlib.Tactic

/-! Extension of the actual tangent and normal frames. The normal first
polars restrict to quadratic polynomials on the tangent space even over a
finite ground field, so each of the two matrix identities extends to all
geometric tangent vectors. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.MovingEightPair
variable {k : Type} [Field k]

abbrev geometricMap {m n : ℕ} (L : Vec k m →ₗ[k] Vec k n) := (L.toMatrix'.map (algebraMap k (Alg k))).mulVecLin

def geometricMember {m : ℕ} (P : Pencil k m) (t : Vec (Alg k) 2) : Mat (Alg k) m :=
  t 0 • P.M₀.map (algebraMap k (Alg k))+t 1 • P.M₁.map (algebraMap k (Alg k))

private theorem axis_map {m : ℕ} (i : Fin m) : extendVec (algebraMap k (Alg k)) (Pi.single i (1:k))=Pi.single i 1 := by
  funext j; by_cases h : i=j <;> simp [extendVec,h]

/-- The original complementary frames remain complementary. Their tangent
range equals the geometric scalar extension of the original tangent range. -/
theorem tangentFrame_baseChange_allWidths {m : ℕ} (L : Vec k m →ₗ[k] Vec k (m+2)) (N : Vec k 2 →ₗ[k] Vec k (m+2))
    (E : (Vec k m × Vec k 2) ≃ₗ[k] Vec k (m+2)) (split : ∀ x t,E (x,t)=L x+N t) :
    ∃ J : (Vec (Alg k) m × Vec (Alg k) 2) ≃ₗ[Alg k] Vec (Alg k) (m+2),
      (∀ x t,J (x,t)=geometricMap L x+geometricMap N t) ∧ (geometricMap L).range=baseSpace L.range := by
  let ι := algebraMap k (Alg k)
  let W := (geometricMap L).coprod (geometricMap N)
  have extendAdd (x y : Vec k (m+2)) : extendVec ι (x+y)=extendVec ι x+extendVec ι y := by funext j; exact map_add ι _ _
  have axes (i : Fin (m+2)) : Pi.single i (1:Alg k)∈W.range := by
    obtain ⟨⟨x,t⟩,eq⟩ := E.surjective (Pi.single i (1:k))
    refine ⟨(extendVec ι x,extendVec ι t),?_⟩
    change geometricMap L (extendVec ι x)+geometricMap N (extendVec ι t)=_
    rw [geometricQuotient_extendVec,geometricQuotient_extendVec,←extendAdd,←split,eq,axis_map]
  have sur : Function.Surjective W := by
    apply LinearMap.range_eq_top.mp; apply top_unique
    rw [←(Pi.basisFun (Alg k) (Fin (m+2))).span_eq]
    exact Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; simpa using axes i)
  have size : finrank (Alg k) (Vec (Alg k) m × Vec (Alg k) 2)=finrank (Alg k) (Vec (Alg k) (m+2)) := by simp [finrank_prod]
  let J := LinearEquiv.ofBijective W ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank size).mpr sur,sur⟩
  have injL : Function.Injective L := by
    intro x y eq; have hit : E (x,0)=E (y,0) := by rw [split,split,eq]
    exact congrArg Prod.fst (E.injective hit)
  have injG : Function.Injective (geometricMap L) := by
    intro x y eq; have hit : W (x,0)=W (y,0) := by change geometricMap L x+geometricMap N 0=geometricMap L y+geometricMap N 0; rw [eq]
    exact congrArg Prod.fst (J.injective hit)
  have incl : baseSpace L.range≤(geometricMap L).range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨extendVec ι x,geometricQuotient_extendVec L x⟩
  refine ⟨J,fun _ _ ↦ rfl,(Submodule.eq_of_le_of_finrank_le incl ?_).symm⟩
  rw [baseSpace_finrank,LinearMap.finrank_range_of_inj injG,LinearMap.finrank_range_of_inj injL,finrank_fin_fun,finrank_fin_fun]

theorem tangentFrame_baseChange (L : Vec k 6 →ₗ[k] Vec k 8) (N : Vec k 2 →ₗ[k] Vec k 8)
    (E : (Vec k 6 × Vec k 2) ≃ₗ[k] Vec k 8) (split : ∀ x t,E (x,t)=L x+N t) :
    ∃ J : (Vec (Alg k) 6 × Vec (Alg k) 2) ≃ₗ[Alg k] Vec (Alg k) 8,
      (∀ x t,J (x,t)=geometricMap L x+geometricMap N t) ∧ (geometricMap L).range=baseSpace L.range :=
  tangentFrame_baseChange_allWidths L N E split

private def quadPoly {m : ℕ} (M : Mat k m) : Poly k m := ∑ i,∑ j,C (M i j)*(X i*X j)
private theorem quadPoly_hom {m : ℕ} (M : Mat k m) : (quadPoly M).IsHomogeneous 2 :=
  IsHomogeneous.sum _ _ _ fun i _ ↦ IsHomogeneous.sum _ _ _ fun j _ ↦ ((isHomogeneous_X k i).mul (isHomogeneous_X k j)).C_mul _
private theorem quadPoly_eval {m : ℕ} (M : Mat k m) (x : Vec k m) : eval x (quadPoly M)=quad M x := by
  simp [quadPoly,quad,dot,mulVec,dotProduct,Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring

private theorem polar_map {n : ℕ} (F : Poly k n) (v : Vec k n) : geometric (polar F v)=polar (geometric F) (extendVec (algebraMap k (Alg k)) v) := by
  simp only [geometric,polar,map_sum,smul_eq_C_mul,map_mul,MvPolynomial.map_C,pderiv_map,extendVec]

/-- Equality at all ground points identifies the two homogeneous quadrics,
including over finite fields. The resulting normal pencil identity holds
at every geometric normal direction and tangent vector. -/
theorem tangentPolar_baseChange_allWidths {m n : ℕ} {F : Poly k n} (hom : F.IsHomogeneous 3) (L : Vec k m →ₗ[k] Vec k n)
    (N : Vec k 2 →ₗ[k] Vec k n) (P : Pencil k m)
    (tangent : ∀ t x,quad (P.matrix t) x=eval (L x) (polar F (N t))) (t : Vec (Alg k) 2) (x : Vec (Alg k) m) :
    quad (geometricMember P t) x=eval (geometricMap L x) (polar (geometric F) (geometricMap N t)) := by
  let ι := algebraMap k (Alg k)
  have fieldSize : (2:ℕ)≤Cardinal.mk k := by
    let h : Function.Injective (![0,1] : Vec k 2) := by intro i j eq; fin_cases i <;> fin_cases j <;> simp_all
    simpa using Cardinal.mk_le_of_injective h
  have eqn (i : Fin 2) : quadPoly (P.matrix (Pi.single i 1))=linearPullback L (polar F (N (Pi.single i 1))) :=
    (quadPoly_hom _).funext_of_le_card (homogeneous_linearPullback _ (cubicPolar_homogeneous hom _))
      (fun u ↦ (quadPoly_eval _ _).trans ((tangent _ _).trans (eval_linearPullback ..).symm)) fieldSize
  have axis (i : Fin 2) : quad ((P.matrix (Pi.single i 1)).map ι) x=
      eval (geometricMap L x) (polar (geometric F) (geometricMap N (Pi.single i 1))) := by
    have eq := congrArg (fun q : Poly k m ↦ eval x (MvPolynomial.map ι q)) (eqn i)
    have mapped (M : Mat k m) : MvPolynomial.map ι (quadPoly M)=quadPoly (M.map ι) := by simp [quadPoly]
    rw [mapped,quadPoly_eval,linearPullback_baseChange,eval_linearPullback] at eq
    rw [←axis_map (k:=k) i,geometricQuotient_extendVec,←polar_map]
    exact eq
  have a : P.matrix (Pi.single 0 1)=P.M₀ := by simp [Pencil.matrix]
  have b : P.matrix (Pi.single 1 1)=P.M₁ := by simp [Pencil.matrix]
  rw [evalPolar_directionCoordinates (geometric F) (geometricMap N) _ t,Fin.sum_univ_two,←axis,←axis,a,b]
  change x ⬝ᵥ (t 0 • P.M₀.map ι+t 1 • P.M₁.map ι) *ᵥ x=t 0*(x ⬝ᵥ P.M₀.map ι *ᵥ x)+t 1*(x ⬝ᵥ P.M₁.map ι *ᵥ x)
  simp only [add_mulVec,dotProduct_add,smul_mulVec,dotProduct_smul,smul_eq_mul]

theorem tangentPolar_baseChange {F : Poly k 8} (hom : F.IsHomogeneous 3) (L : Vec k 6 →ₗ[k] Vec k 8)
    (N : Vec k 2 →ₗ[k] Vec k 8) (P : Pencil k 6)
    (tangent : ∀ t x,quad (P.matrix t) x=eval (L x) (polar F (N t))) (t : Vec (Alg k) 2) (x : Vec (Alg k) 6) :
    quad (geometricMember P t) x=eval (geometricMap L x) (polar (geometric F) (geometricMap N t)) :=
  tangentPolar_baseChange_allWidths hom L N P tangent t x

end DimensionGrowth.MovingEightPair
