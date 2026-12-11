/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularPencils.RegularPencilRadicalTrace
public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.GeometricFlagBorderHeight
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.TransverseFlagQuotient
import all DimensionGrowth.Proofs.QuadraticForms.Geometry.NormalForms.NormalFrameProjection
import DimensionGrowth.Proofs.Arithmetic.Heights.CoefficientHeights.AffineChartGridHeight
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.GeometricHessianSamples
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannAnnihilator
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! The determinant of the tangential Hessian on the quotient S/A in
the regular quotient count in eight effective variables. All the sampled bordered minors carry the same two
Plücker factors from A. Interpolation in the original coordinates
retains the height of the entire determinant polynomial. -/

@[expose] public noncomputable section
open Matrix Module MvPolynomial Height
namespace DimensionGrowth

variable {k : Type} [Field k] {n b : ℕ}

def pencilGramMatrix (F : Poly k n) (J : Matrix (Fin n) (Fin b) k) : Mat (Poly k n) b :=
  (Jᵀ.map C) * Matrix.of (fun i j ↦ pderiv i (pderiv j F)) * (J.map C)

theorem pencilGramMatrix_eval (F : Poly k n) (J : Matrix (Fin n) (Fin b) k) (x : Vec k n) :
    (pencilGramMatrix F J).map (eval x)=Jᵀ*hessian F x*J := by
  have constMap {ι κ : Type} (A : Matrix ι κ k) : (A.map (C : k →+* Poly k n)).map (eval x)=A :=
    Matrix.ext (fun i j ↦ eval_C (A i j))
  rw [pencilGramMatrix,Matrix.map_mul,Matrix.map_mul,constMap,constMap]
  rfl

theorem pencilGramDet_homogeneous {F : Poly k n} (hom : F.IsHomogeneous 3)
    (J : Matrix (Fin n) (Fin b) k) : (pencilGramMatrix F J).det.IsHomogeneous b := by
  apply detHom
  intro i j
  change (∑ l, (∑ m, C (J m i)*pderiv m (pderiv l F)) * C (J l j)).IsHomogeneous 1
  apply IsHomogeneous.sum
  intro l _
  rw [mul_comm]
  exact (IsHomogeneous.sum _ _ _ (fun m _ ↦
    (show (pderiv m (pderiv l F)).IsHomogeneous 1 from
      (show (pderiv l F).IsHomogeneous 2 from hom.pderiv).pderiv).C_mul _)).C_mul _

theorem pencilGramDet_map {L : Type} [Field L] (φ : k →+* L) (F : Poly k n) (J : Matrix (Fin n) (Fin b) k) :
    map φ (pencilGramMatrix F J).det=(pencilGramMatrix (map φ F) (J.map φ)).det := by
  have C_map {ι κ : Type} (A : Matrix ι κ k) :
      (A.map (C : k →+* Poly k n)).map (map φ)=(A.map φ).map C :=
    Matrix.ext (fun i j ↦ MvPolynomial.map_C φ (A i j))
  have h_map : (Matrix.of (fun i j ↦ pderiv i (pderiv j F))).map (map φ)=
      Matrix.of (fun i j ↦ pderiv i (pderiv j (map φ F))) := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.map_apply,Matrix.of_apply,pderiv_map]
  simp only [RingHom.map_det,RingHom.mapMatrix_apply,pencilGramMatrix,Matrix.map_mul,C_map,h_map]
  rfl

/-- A matrix of tangential lifts and original quotient coordinates
gives the sharp product of heights, independently of the frame's
size. Only nonvanishing of the quotient determinant is required. -/
theorem pencilGramDet_height (K : Type) [Field K] [NumberField K] (n b : ℕ) (nb : 0<b) (nn : 0<n) :
    ∃ C≥(1:ℝ), ∀ (F : Poly K n) (W : Matrix (Fin 2) (Fin n) K)
      (B : Matrix (Fin b) (Fin n) K) (J : Matrix (Fin n) (Fin b) K),
      F.IsHomogeneous 3 → Function.Surjective W.mulVec → Function.Surjective (fromRows W B).mulVec →
      (∀ v x y : Vec K n, W *ᵥ x=0 → W *ᵥ y=0 →
        x ⬝ᵥ hessian F v *ᵥ y=(B *ᵥ x) ⬝ᵥ (Jᵀ*hessian F v*J) *ᵥ (B *ᵥ y)) →
      (pencilGramMatrix F J).det≠0 →
      planeHeight (fromRows W B).mulVecLin.ker^2 * coeffHeight (pencilGramMatrix F J).det ≤
        C*coeffHeight F^b*planeHeight W.mulVecLin.ker^2 := by
  classical
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero nn.ne'
  let I := Fin m → Fin (b+1)
  let grid (i : I) := affineChartGridPoint K i
  obtain ⟨g,hg,interp⟩ := affineChartGrid_height K m b
  obtain ⟨c,hc,cost⟩ := rationalHessianSamples_height
    (fun i : I × Fin (m+1) × Fin (m+1) ↦ affineChartGridPoint ℚ i.1) (fun i ↦ i.2.1) (fun i ↦ i.2.2)
  let M : ℝ := ((2+(2+b)).factorial : ℝ)^finrank ℚ K
  let C := g*M*(c^finrank ℚ K)^b
  have hm : 1≤M := one_le_pow₀ (by exact_mod_cast Nat.factorial_pos _)
  have cpos : 1≤C := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hg hm)
    (one_le_pow₀ (one_le_pow₀ hc))
  refine ⟨C,cpos,?_⟩
  intro F W B J hom sur onto pair nz
  let D := (pencilGramMatrix F J).det
  let P := fromRows W B
  let p := rowMinor P
  let d (i : I) := eval (grid i) D
  let G (i : I) := hessian F (grid i)
  let tensor (t : I × Fin (m+1) × Fin (m+1)) := G t.1 t.2.1 t.2.2
  have nd : d≠0 := fun zero ↦ nz (affineChartGrid_detects D (pencilGramDet_homogeneous hom J)
    (congrFun zero))
  have value (i : I) : d i=(Jᵀ*G i*J).det :=
    ((eval (grid i)).map_det _).trans (congrArg Matrix.det (pencilGramMatrix_eval F J (grid i)))
  have nt : tensor≠0 := by
    intro z
    apply nd
    funext i
    have zero : G i=0 := Matrix.ext (fun a t ↦ congrFun z (i,a,t))
    let _ : Nonempty (Fin b) := ⟨⟨0,nb⟩⟩
    rw [value,zero,Matrix.mul_zero,Matrix.zero_mul,Matrix.det_zero]
    rfl
  have independent {α : Type} [Fintype α] [DecidableEq α] (T : Matrix α (Fin (m+1)) K)
      (full : Function.Surjective T.mulVec) : LinearIndependent K T.row :=
    linearIndependent_iff_card_eq_finrank_span.mpr (by
      rw [Set.finrank,T.finrank_span_range_row,Matrix.mulVec_surjective_iff_rank_eq_card.mp full])
  obtain ⟨j,nonzero⟩ := some_minor_ne_zero W (independent W sur)
  have nW : rowMinor W≠0 := fun z ↦ nonzero (congrFun z j)
  obtain ⟨u,nu⟩ := some_minor_ne_zero P (independent P onto)
  have np : p^2≠0 := fun z ↦ pow_ne_zero 2 nu (congrFun z u)
  let δ := flagBorderUnit K (Fin 2)
  let output (i : ((Fin 2 ⊕ Fin b) → Fin (m+1)) × I) :=
    (fromBlocks 0 (W.submatrix id i.1) (W.submatrix id i.1)ᵀ ((G i.2).submatrix i.1 i.1)).det
  have identity : output=δ • (fun i ↦ (p^2) i.1*d i.2) := by
    funext i
    have eq := transverseFlag_border_identity W sur B (Jᵀ*G i.2*J) (G i.2) 1
      (fun x y hx hy ↦ (pair (grid i.2) x y hx hy).trans (one_mul _).symm) i.1
    change output i=_ at eq
    rw [eq]
    simp only [δ,p,P,Pi.smul_apply,smul_eq_mul,Pi.pow_apply,one_pow,mul_one,value]
    ring
  have hW := commonKernel_planeHeight W (independent W sur)
  have hA := sumRows_kernelHeight P onto
  have height := geometricFlag_borderHeight (R:=b) W nW G nt
  change mulHeight output≤M*mulHeight (rowMinor W)^2*mulHeight tensor^b at height
  have nδ : δ≠0 := flagBorderUnit_ne_zero K (Fin 2)
  rw [identity,mulHeight_smul_eq_mulHeight _ nδ,
    mulHeight_fun_mul_eq np nd,mulHeight_pow,←hA,←hW] at height
  have gridMap (i : I) : (algebraMap ℚ K) ∘ affineChartGridPoint ℚ i=grid i := by
    funext j
    cases j using Fin.lastCases <;> simp [grid,affineChartGridPoint]
  have tHeight : mulHeight tensor≤c^finrank ℚ K*coeffHeight F := by
    simpa only [tensor,G,←gridMap] using cost K F hom.totalDegree_le
  have interpolation := interp D (pencilGramDet_homogeneous hom J)
  calc
    _ ≤ planeHeight P.mulVecLin.ker^2*(g*mulHeight d) :=
      mul_le_mul_of_nonneg_left interpolation (sq_nonneg _)
    _ = g*(planeHeight P.mulVecLin.ker^2*mulHeight d) := by ring
    _ ≤ g*(M*planeHeight W.mulVecLin.ker^2*(c^finrank ℚ K*coeffHeight F)^b) := by
      apply mul_le_mul_of_nonneg_left (height.trans ?_) (zero_le_one.trans hg)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mulHeight_pos _).le tHeight _) (by positivity)
    _ = _ := by rw [mul_pow]; dsimp only [C]; ring

end DimensionGrowth
