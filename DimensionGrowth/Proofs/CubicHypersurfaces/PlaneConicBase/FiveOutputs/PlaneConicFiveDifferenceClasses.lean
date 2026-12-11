/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FiveOutputs.PlaneConicFiveKernelDescent
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.QuaternaryModels.FourNormalPolarClasses
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreKernelPolarRanks
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.TransverseQuadricIrreducibility
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.TernaryModels.TernaryVertexQuotient
import DimensionGrowth.Proofs.QuadraticForms.Geometry.NormalForms.InvariantRankZeroExceptions
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.GeometricHessianWitness
import Mathlib.Algebra.MvPolynomial.Funext

/-! Actual differences of zeros of the five-output cubic off the marked
hyperplane. A rank-three ternary coefficient either supplies a regular
polar, or the fibre loses a further direction inside the free space. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

private theorem planeConicFive_freePolar_rank {k : Type} [Field k] [CharZero k] {n : ℕ}
    {F : Poly k n} (hom : F.IsHomogeneous 3) {A : Mat k 3} (sym : A.IsSymm)
    {G : Poly k 4} (cubic : G.IsHomogeneous 3) {L : Vec k n →ₗ[k] Vec k 5 × Vec k 4} (sur : Function.Surjective L)
    (form : ∀ x,eval x F=dot (L x).1 (planeConicFiveValues A (L x).2)+eval (L x).2 G)
    {h : Vec k n} (free : (L h).2=0) (nz : (L h).1 0≠0) : A.rank≤(hessian F h).rank := by
  obtain ⟨R,right⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr sur)
  let J : Vec k 3 →ₗ[k] Vec k 4 := LinearMap.vecCons 0 LinearMap.id
  let W := R.comp ((LinearMap.inr k (Vec k 5) (Vec k 4)).comp J)
  have sec (z : Vec k 3) : L (W z)=(0,Fin.cons 0 z) := DFunLike.congr_fun right _
  let c := (L h).1 0
  have eq : linearPullback W (polar F h)=flagFrameQuadric (c • A) := by
    apply MvPolynomial.funext
    intro z
    rw [eval_linearPullback,(planeConicFive_kernelPolar F hom A G cubic L form h free).2,sec,flagFrameQuadric_eval]
    simp [planeConicFiveValues,dot,Fin.sum_univ_succ,quad,c,smul_mulVec,smul_eq_mul]
    ring
  have bound := effective_pullback_le_effective W (polar F h)
  rw [eq,flagFrameQuadric_effective _ (sym.smul c),
    Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero nz),
    ←quadricHessian_rank_effective (cubicPolar_homogeneous hom h)] at bound
  rw [←show quadricHessian k n (polar F h)=hessian F h from cubicHessianMap_apply hom h]
  exact bound

/-- A fibre of zeros whose differences stay in the free space loses a
further direction there, tested by the square of the nonzero normal coordinate. -/
theorem planeConicFive_differenceSpace_of_le_free {K : Type} [Field K] [CharZero K] {n : ℕ} {F : Poly K n}
    {U H E : Submodule K (Vec K n)} {A : Mat (Alg K) 3} {G : Poly (Alg K) 4}
    {L : Vec (Alg K) n →ₗ[Alg K] Vec (Alg K) 5 × Vec (Alg K) 4} (sur : Function.Surjective L)
    (form : ∀ x,eval x (geometric F)=dot (L x).1 (planeConicFiveValues A (L x).2)+eval (L x).2 G)
    (normal : ∀ x,x∈baseSpace U ↔ (L x).2=0) (cut : ∀ x,x∈baseSpace H ↔ (L x).2 0=0)
    (free : ∀ x,x∈baseSpace E ↔ (L x).1 0=0 ∧ (L x).2=0)
    (Z : Set (Vec K n)) (zeros : ∀ x∈Z,eval x F=0) {p : Vec K n} (hp : p∈Z) (off : p∉H)
    (down : quotientFibreSpan U Z p≤E) :
    finrank K (quotientFibreSpan U Z p)+6≤n ∧ ∃ H',invariantSection F H' (quotientFibreSpan U Z p) := by
  let P := quotientFibreSpan U Z p
  let k := Alg K
  let φ := algebraMap K k
  let e : Vec K n →ₗ[K] Vec k n := LinearMap.pi fun i ↦ (Algebra.linearMap K k).comp (LinearMap.proj i)
  have ground (V : Submodule K (Vec K n)) (v : Vec K n) : e v∈baseSpace V ↔ v∈V := by
    change v∈planeFieldPoints K (baseSpace V) ↔ _
    rw [show planeFieldPoints K (baseSpace V)=V from planeFieldPoints_extension V]
  have difference {x : Vec K n} (eq : U.mkQ x=U.mkQ p) : x-p∈U :=
    (Submodule.Quotient.mk_eq_zero U).mp ((map_sub U.mkQ x p).trans (sub_eq_zero.mpr eq))
  have incl : baseSpace P≤baseSpace E := Submodule.span_mono (Set.image_mono down)
  let t := (L (e p)).2
  let g := (dotProductEquiv k (Fin 5) (planeConicFiveValues A t)).comp ((LinearMap.fst k _ _).comp L)
  have van : baseSpace P≤g.ker := by
    let a := (g.restrictScalars K).comp e
    have inKer : P≤a.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨x,⟨hx,cls⟩,rfl⟩
      have dn := (normal _).mp ((ground U _).mpr (difference cls))
      have zero (v : Vec K n) (mem : v∈Z) : eval (e v) (geometric F)=0 :=
        (MvPolynomial.map_eval φ v F).symm.trans ((congrArg φ (zeros v mem)).trans φ.map_zero)
      have eq : e x=e p+e (x-p) := by rw [←map_add,add_sub_cancel]
      have val := zero x hx
      rw [eq,form,map_add,Prod.snd_add,dn,add_zero,Prod.fst_add] at val
      have orig := zero p hp
      rw [form] at orig
      change (L (e p)).1 ⬝ᵥ _ + _=0 at orig
      change ((L (e p)).1+(L (e (x-p))).1) ⬝ᵥ _ + _=0 at val
      rw [add_dotProduct] at val
      change planeConicFiveValues A t ⬝ᵥ (L (e (x-p))).1=0
      rw [dotProduct_comm]
      linear_combination val-orig
    apply Submodule.span_le.mpr
    rintro _ ⟨v,hv,rfl⟩
    exact inKer hv
  have tx : t 0≠0 := fun z ↦ off ((ground H p).mp ((cut _).mpr z))
  obtain ⟨v,hv⟩ := sur (Pi.single (1:Fin 5) 1,0)
  have inside := (free v).mpr (by simp [hv])
  have outside : v∉g.ker := by
    intro killed
    change planeConicFiveValues A t ⬝ᵥ (L v).1=0 at killed
    have eq : t 0*t 0=0 := by simpa [hv,planeConicFiveValues,dotProduct_single] using killed
    exact (mul_ne_zero tx tx) eq
  have strict := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne incl (fun eq ↦ outside (van (eq ▸ inside))))
  rw [baseSpace_finrank,baseSpace_finrank] at strict
  obtain ⟨dim,H',inv⟩ := planeConicFive_freeInvariant F E ⟨A,G,L,sur,form,free⟩
  change finrank K P+6≤n ∧ _
  exact ⟨by omega,H',inv.1,down.trans inv.2.1,fun x hx v hv ↦ inv.2.2 x hx v (down hv)⟩

/-- Outside the marked hyperplane an actual fibre of low polar rank
has codimension at least six in the original space. Its directions
preserve the distinguished hyperplane section. -/
theorem planeConicFive_differenceSpace {K : Type} [Field K] [CharZero K] {n : ℕ} {F : Poly K n}
    (hom : F.IsHomogeneous 3) {U H E : Submodule K (Vec K n)}
    {A : Mat (Alg K) 3} (sym : A.IsSymm) (rk : 3≤A.rank)
    {G : Poly (Alg K) 4} (cubic : G.IsHomogeneous 3) {L : Vec (Alg K) n →ₗ[Alg K] Vec (Alg K) 5 × Vec (Alg K) 4}
    (sur : Function.Surjective L)
    (form : ∀ x,eval x (geometric F)=dot (L x).1 (planeConicFiveValues A (L x).2)+eval (L x).2 G)
    (normal : ∀ x,x∈baseSpace U ↔ (L x).2=0) (cut : ∀ x,x∈baseSpace H ↔ (L x).2 0=0)
    (free : ∀ x,x∈baseSpace E ↔ (L x).1 0=0 ∧ (L x).2=0)
    (Z : Set (Vec K n)) (zeros : ∀ x∈Z,eval x F=0) {p : Vec K n} (hp : p∈Z) (off : p∉H)
    (low : ∀ h∈quotientFibreSpan U Z p,(hessian F h).rank≤2) :
    finrank K (quotientFibreSpan U Z p)+6≤n ∧ ∃ H',invariantSection F H' (quotientFibreSpan U Z p) := by
  let P := quotientFibreSpan U Z p
  have difference {x : Vec K n} (eq : U.mkQ x=U.mkQ p) : x-p∈U :=
    (Submodule.Quotient.mk_eq_zero U).mp ((map_sub U.mkQ x p).trans (sub_eq_zero.mpr eq))
  have subU : P≤U := Submodule.span_le.mpr (by rintro _ ⟨x,hx,rfl⟩; exact difference hx.2)
  have inclU : baseSpace P≤baseSpace U := Submodule.span_mono (Set.image_mono subU)
  have incl : baseSpace P≤baseSpace E := by
    intro h hh
    have hn := (normal h).mp (inclU hh)
    apply (free h).mpr
    refine ⟨?_,hn⟩
    by_contra nz
    obtain ⟨v,hv,high⟩ := hessianRank_groundSubspaceWitness F P hh
      (rk.trans (planeConicFive_freePolar_rank (hom.map _) sym cubic sur form hn nz))
    exact (by have := low v hv;omega : False)
  have down : P≤E := fun v hv ↦ by
    rw [← show planeFieldPoints K (baseSpace E)=E from planeFieldPoints_extension E]
    exact incl (Submodule.subset_span ⟨v,hv,rfl⟩)
  exact planeConicFive_differenceSpace_of_le_free sur form normal cut free Z zeros hp off down

end DimensionGrowth
