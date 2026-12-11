/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegrePolarHeight
public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreKernelDescent
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.GeometricPlaneHeights
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.VertexDisplacements
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.GeometricHessianSamples

/-! The mixed-polar height inequality descends from any field containing
the eight rows. Raising all three ground-field heights to the extension
degree cancels that degree and keeps the constant uniform in the frame. -/

public noncomputable section
open Module Matrix MvPolynomial DimensionGrowth.SegrePolar
namespace DimensionGrowth

private theorem scalarExtension_cubicKernel {K E : Type} [Field K] [Field E] [Algebra K E] {n : ℕ}
    (F : Poly K n) : planeFieldExtension E (kernelSpace F) = kernelSpace (map (algebraMap K E) F) := by
  let ι := algebraMap K E
  have dim {k : Type} [Field k] (f : Poly k n) : effective f+finrank k (kernelSpace f)=n := by
    rw [kernelSpace,(vertex_kernel_rank f).1,Submodule.span_eq]
    exact (vertex_kernel_rank f).2
  apply Submodule.eq_of_le_of_finrank_eq
  · apply Submodule.span_le.mpr
    rintro _ ⟨v,hv,rfl⟩
    apply Submodule.subset_span
    have h : polar F v=0 := by
      rwa [kernelSpace,(vertex_kernel_rank F).1,Submodule.span_eq] at hv
    have eq := congrArg (MvPolynomial.map ι) h
    simpa only [vertex,Set.mem_ofPred_eq,polar,smul_eq_C_mul,map_sum,map_mul,MvPolynomial.map_C,
      pderiv_map,extendVec,Function.comp_apply,map_zero] using eq
  · rw [planeFieldExtension_finrank]
    have over := dim (map ι F)
    rw [effective_baseChange F] at over
    exact Nat.add_left_cancel ((dim F).trans over.symm)

private theorem segreFrame_vertex {k : Type} [Field k] [CharZero k] {n : ℕ} (F : Poly k n)
    (rank : effective F=8) (L : Vec k n →ₗ[k] Vec k 4 × Vec k 4) (sur : Function.Surjective L)
    (G : Poly k 4) (values : ∀ x, eval x F=dot (L x).1 (segreFourValues (L x).2)+eval (L x).2 G) :
    L.ker=kernelSpace F := by
  apply Submodule.eq_of_le_of_finrank_eq
  · intro v hv
    apply Submodule.subset_span
    change polar F v=0
    apply MvPolynomial.funext
    intro x
    rw [SegrePolar.freePolar (G:=fun z ↦ eval z G) values (congrArg Prod.snd (show L v=0 from hv))]
    rw [show L v=0 from hv]
    simp [dot]
  · have d := L.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_prod,finrank_fin_fun,finrank_fin_fun] at d
    have v : effective F+finrank k (kernelSpace F)=n := by
      rw [kernelSpace,(vertex_kernel_rank F).1,Submodule.span_eq]
      exact (vertex_kernel_rank F).2
    omega

private theorem descends_surjective {k E ι : Type} [Field k] [Field E] [Algebra k E] [Fintype ι]
    {n : ℕ} (P : Matrix ι (Fin n) k) (sur : Function.Surjective (P.map (algebraMap k E)).mulVec) :
    Function.Surjective P.mulVec := by
  have ind : LinearIndependent E (P.map (algebraMap k E)).row :=
    linearIndependent_iff_card_eq_finrank_span.mpr (by
      rw [Set.finrank,Matrix.finrank_span_range_row,Matrix.mulVec_surjective_iff_rank_eq_card.mp sur])
  apply LinearIndependent.mulVec_surjective
  exact (linearIndependent_algebraMap_comp_iff (v:=P.row) (S:=E)).mp ind

theorem rationalSegreKernel_vertexProductHeight (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ (F : Poly K n) (S : Submodule K (Vec K n)), F.IsHomogeneous 3 →
      effective F=8 → rationalSegreKernel F S →
      planeHeight S * planeHeight (kernelSpace F) ≤ C * (coeffHeight F)^4 := by
  classical
  obtain ⟨c,hc,field⟩ := SegrePolar.frame_fieldHeight n
  refine ⟨c^finrank ℚ K,one_le_pow₀ hc,?_⟩
  rintro F S hom rank ⟨L,G,sur,values,kernel⟩
  let W := normalMatrix L
  let T := freeMatrix L
  let rows := fromRows W T
  let coefficients (t : (Fin 4 ⊕ Fin 4) × Fin n) := rows t.1 t.2
  obtain ⟨E,finite,_,contains,_⟩ := commonField_geometricPlanes K
    (fun _ : Unit ↦ baseSpace S) coefficients
  let _ : FiniteDimensional K E := finite
  let _ : NumberField E := NumberField.of_module_finite K E
  let ι := E.val.toRingHom
  let ext := extendVec (n:=n) ι
  let W' : Matrix (Fin 4) (Fin n) E := Matrix.of fun i j ↦ ⟨W i j,contains (.inl i,j)⟩
  let T' : Matrix (Fin 4) (Fin n) E := Matrix.of fun i j ↦ ⟨T i j,contains (.inr i,j)⟩
  let rows' := fromRows W' T'
  have wmap : W'.map ι=W := rfl
  have tmap : T'.map ι=T := rfl
  have rmap : rows'.map ι=rows := by ext i j; cases i <;> rfl
  have wGeom : Function.Surjective W.mulVec := fun z ↦ by
    obtain ⟨x,hx⟩ := sur (0,z)
    exact ⟨x,(normalMatrix_apply L _).trans (congrArg Prod.snd hx)⟩
  have rGeom : Function.Surjective rows.mulVec := fun z ↦ by
    obtain ⟨x,hx⟩ := sur (z ∘ Sum.inr,z ∘ Sum.inl)
    refine ⟨x,?_⟩
    dsimp only [rows,W,T]
    rw [fromRows_mulVec,normalMatrix_apply,freeMatrix_apply,hx]
    funext i
    cases i <;> rfl
  have liftW := descends_surjective (E:=Alg K) W' (wmap.symm ▸ wGeom)
  have liftR := descends_surjective (E:=Alg K) rows' (rmap.symm ▸ rGeom)
  let f := map (algebraMap K E) F
  have fExt : map ι f=geometric F := by
    rw [show f=_ from rfl,MvPolynomial.map_map]
    exact congrArg (fun φ : K →+* Alg K ↦ map φ F) (RingHom.ext E.val.commutes)
  have mv {α : Type} (P : Matrix α (Fin n) E) (v : Vec E n) :
      ι ∘ (P *ᵥ v)=(P.map ι) *ᵥ ext v := funext (ι.map_mulVec P v)
  have w (x) : ι ∘ (W' *ᵥ x)=W *ᵥ ext x := mv W' x
  have t (x) : ι ∘ (T' *ᵥ x)=T *ᵥ ext x := mv T' x
  have mappedFirst (v : Vec E 4) : ι ∘ first v=first (ι ∘ v) := by funext i; fin_cases i <;> rfl
  have mappedLast (v : Vec E 4) : ι ∘ last v=last (ι ∘ v) := by funext i; fin_cases i <;> rfl
  have mappedOuter (a b : Vec E 2) : ι ∘ outer a b=outer (ι ∘ a) (ι ∘ b) := by
    funext i
    fin_cases i <;> exact ι.map_mul _ _
  have zero {α : Type} : ι ∘ (0 : α → E)=0 := funext fun _ ↦ ι.map_zero
  have mix (v) (hv : W' *ᵥ v=0) (x y) (hy : first (W' *ᵥ y)=0) :
      x ⬝ᵥ hessian f v *ᵥ y=outer (first (W' *ᵥ x)) (last (W' *ᵥ y)) ⬝ᵥ (T' *ᵥ v) := by
    apply ι.injective
    have mat : (hessian f v).map ι=hessian (geometric F) (ext v) := by
      rw [←fExt]
      exact Matrix.ext fun i j ↦ (hessianSamples_map ι f v i j).symm
    rw [ι.map_dotProduct,mv,mat,ι.map_dotProduct,mappedOuter,mappedFirst,mappedLast,w,w,t]
    apply SegrePolar.mixedHessian (hom.map _) (G:=fun z ↦ eval z G) values
    · rw [←w,hv,zero]
    · rw [←w,←mappedFirst,hy,zero]
  have rk : L.ker=baseSpace (kernelSpace F) := (segreFrame_vertex (geometric F)
    ((effective_baseChange F).trans rank) L sur G values).trans (scalarExtension_cubicKernel (E:=Alg K) F).symm
  have eqzero {α : Type} (z : α → E) : z=0 ↔ ι ∘ z=0 := by
    constructor
    · rintro rfl; exact zero
    · intro h; exact funext fun i ↦ ι.injective ((congrFun h i).trans ι.map_zero.symm)
  have descended (P : Submodule K (Vec K n)) :
      planeFieldPoints E (baseSpace P)=planeFieldExtension E P := by
    change planeFieldPoints E (planeFieldExtension (Alg K) P)=_
    rw [←planeFieldExtension_tower (L:=E),planeFieldPoints_extension]
  have kW : W'.mulVecLin.ker=planeFieldExtension E S := by
    rw [←descended]
    ext v
    change W' *ᵥ v=0 ↔ ext v∈baseSpace S
    rw [eqzero,w,normalMatrix_apply]
    exact kernel _
  have kR : rows'.mulVecLin.ker=planeFieldExtension E (kernelSpace F) := by
    rw [←descended]
    ext v
    change rows' *ᵥ v=0 ↔ ext v∈baseSpace (kernelSpace F)
    rw [eqzero,mv,rmap]
    dsimp only [rows,W,T]
    rw [fromRows_mulVec,normalMatrix_apply,freeMatrix_apply,←rk]
    change Sum.elim (L (ext v)).2 (L (ext v)).1=0 ↔ L (ext v)=0
    exact ⟨fun eq ↦ Prod.ext (funext fun i ↦ congrFun eq (.inr i)) (funext fun i ↦ congrFun eq (.inl i)),
      fun eq ↦ by rw [eq]; funext i; cases i <;> rfl⟩
  have bound := field E f W' T' (hom.map _) liftW liftR mix
  rw [kW,kR,planeHeight_fieldExtension,planeHeight_fieldExtension,show f=_ from rfl,
    coefficientHeight_extension,←finrank_mul_finrank ℚ K E,pow_mul] at bound
  have positive : 0 ≤ c^finrank ℚ K*(coeffHeight F)^4 :=
    mul_nonneg (pow_nonneg (zero_le_one.trans hc) _) (pow_nonneg (Height.mulHeight_pos _).le _)
  apply le_of_pow_le_pow_left₀ (finrank_pos.ne' : finrank K E ≠ 0) positive
  simpa only [mul_pow,pow_right_comm (coeffHeight F) 4 (finrank K E)] using bound

end DimensionGrowth
