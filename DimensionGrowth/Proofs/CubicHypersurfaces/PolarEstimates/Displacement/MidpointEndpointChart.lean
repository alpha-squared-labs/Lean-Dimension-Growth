/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MidpointGaussFibres
public import DimensionGrowth.Statements.Polars
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicSlices
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularCubicParameters
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.FlatTripleSections
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.SectionSingularLocus
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents
import all DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.OppositeScalars.OppositeCubicPhase
import Mathlib.Algebra.MvPolynomial.Funext
import TauCeti.Algebra.MvPolynomial.PDeriv

/-! The affine chart of the actual homogenized midpoint equations. Taking
their first n Jacobian columns controls the two original endpoint gradients;
the hyperplane at infinity is outside this chart. -/

@[expose] public noncomputable section
open Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ} {F : Poly k n}

/-- Taking a derivative in an unfrozen coordinate commutes with freezing
the complementary coordinates, at infinity as well as on the affine chart. -/
theorem pderiv_freezeTrailing_first {s : ℕ} (P : Poly k (n+s)) (z : Vec k s) (i : Fin n) :
    pderiv i (freezeTrailing z P) = freezeTrailing z (pderiv (i.castAdd s) P) := by
  let v : Fin (n+s) → Poly k n := Fin.append X (fun j : Fin s ↦ C (z j))
  change pderiv i (aeval v P) = aeval v (pderiv (i.castAdd s) P)
  rw [pderiv_aeval,Fin.sum_univ_add]
  simp [v,pderiv_X,Pi.single_apply,-Fin.natAdd_eq_addNat]

private theorem midpointEndpointTranslate [Infinite k] [NeZero (2:k)] [NeZero (3:k)]
    (hom : F.IsHomogeneous 3) (h : Vec k n) (s : k) (square : s^2=(4:k)⁻¹) :
    affineTranslate (s • h) F = freezeTrailing (1 : Vec k 1) (midpoint F h 1) +
      C s * freezeTrailing (1 : Vec k 1) (midpoint F h 0) := by
  apply MvPolynomial.funext
  intro y
  have tail : Fin.append y (1 : Vec k 1) (Fin.last n)=1 := Fin.append_right y (1 : Vec k 1) 0
  have left : Fin.append y (1 : Vec k 1) ∘ Fin.castAdd 1 = y := funext (Fin.append_left y (1 : Vec k 1))
  have linear : eval y (linForm (fun i ↦ eval h (pderiv i F)/4)) = (y ⬝ᵥ gradientAt F h)/4 := by
    simp only [linForm,map_sum,map_mul,eval_C,eval_X,dotProduct,gradientAt,Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have eq := cubicResidue_addPolars hom y (s • h)
  simp only [hom.eval_smul,eval_polar_eq_dot_gradient,cubicGradient_smul hom] at eq
  change eval (y+s • h) F = eval y F+s^3*eval h F+(s • h) ⬝ᵥ gradientAt F y+
    y ⬝ᵥ (s^2 • gradientAt F h) at eq
  rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul] at eq
  rw [affineTranslate_eval,eq,map_add,map_mul,eval_C,eval_freezeTrailing,eval_freezeTrailing]
  simp only [midpoint,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,
    map_add,map_mul,map_pow,eval_rename,left,eval_X,tail,one_pow,mul_one,eval_C,linear,eval_polar_eq_dot_gradient]
  change _ = eval y F+(y ⬝ᵥ gradientAt F h)/4+s*(h ⬝ᵥ gradientAt F y+eval h F/4)
  rw [pow_succ (n:=2),square]
  ring

/-- On the last-coordinate-one chart of the homogenized midpoint intersection,
a singular point gives two zeros of F. If both are smooth, their original
gradients are proportional by a nonzero scalar. -/
theorem midpointSingularChart_endpoints [Infinite k] [NeZero (2:k)] [NeZero (3:k)]
    (hom : F.IsHomogeneous 3) (h x : Vec k n)
    (sing : Fin.append (x+(2:k)⁻¹ • h) (1 : Vec k 1) ∈ singularCI (midpoint F h)) :
    eval x F=0 ∧ eval (x+h) F=0 ∧
      (gradientAt F x=0 ∨ gradientAt F (x+h)=0 ∨
        ∃ a : k, a≠0 ∧ gradientAt F (x+h)=a • gradientAt F x) := by
  let t := (2:k)⁻¹
  let y := x+t • h
  let Y := Fin.append y (1 : Vec k 1)
  let J := jacobian (midpoint F h) Y
  let B := J.submatrix id (Fin.castAdd 1)
  have fit : t^2 = (4:k)⁻¹ := by rw [show (4:k)=(2:k)^2 by ring,inv_pow]
  have backward : y+(-t) • h=x := by dsimp [y];rw [neg_smul];abel
  have forward : y+t • h=x+h := by
    dsimp [y]
    rw [add_assoc,←add_smul,show t+t=1 by dsimp [t];field_simp [NeZero.ne (2:k)];exact one_add_one_eq_two,one_smul]
  have zero (i : Fin 2) : eval y (freezeTrailing (1 : Vec k 1) (midpoint F h i))=0 :=
    (eval_freezeTrailing ..).trans (sing.1 i)
  have endpoint (s : k) (hs : s^2=(4:k)⁻¹) : eval (y+s • h) F=0 ∧
      gradientAt F (y+s • h) = B.row 1 + s • B.row 0 := by
    have eq := midpointEndpointTranslate hom h s hs
    refine ⟨by rw [←affineTranslate_eval,eq,map_add,map_mul,zero,zero,mul_zero,add_zero],?_⟩
    funext i
    have der := congrArg (fun Q : Poly k n ↦ eval y (pderiv i Q)) eq
    simp only [affineTranslate_pderiv,affineTranslate_eval,map_add,Derivation.leibniz,pderiv_C,smul_eq_mul,
      mul_zero,add_zero,pderiv_freezeTrailing_first,eval_freezeTrailing,map_mul,eval_C] at der
    exact der
  obtain ⟨onX,gradX⟩ := endpoint (-t) (by rw [neg_sq,fit])
  obtain ⟨onZ,gradZ⟩ := endpoint t fit
  rw [backward] at onX gradX
  rw [forward] at onZ gradZ
  refine ⟨onX,onZ,?_⟩
  by_cases sx : gradientAt F x=0
  · exact Or.inl sx
  by_cases sz : gradientAt F (x+h)=0
  · exact Or.inr (Or.inl sz)
  apply Or.inr (Or.inr ?_)
  by_contra! no
  let M : Matrix (Fin 2) (Fin n) k := Matrix.of (![gradientAt F (x+h),gradientAt F x])
  have ind : LinearIndependent k M.row := linearIndependent_fin2.mpr ⟨sx,fun c hc ↦ by
    have eq : gradientAt F (x+h)=c • gradientAt F x := hc.symm
    by_cases z : c=0
    · exact sz (by simpa [z] using eq)
    exact no c z eq⟩
  have sub : Submodule.span k (Set.range M.row) ≤ Submodule.span k (Set.range B.row) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have mem (j : Fin 2) : B.row j ∈ Submodule.span k (Set.range B.row) :=
      Submodule.subset_span (Set.mem_range_self j)
    fin_cases i
    · change gradientAt F (x+h) ∈ _
      rw [gradZ]
      exact Submodule.add_mem _ (mem 1) (Submodule.smul_mem _ _ (mem 0))
    · change gradientAt F x ∈ _
      rw [gradX]
      exact Submodule.add_mem _ (mem 1) (Submodule.smul_mem _ _ (mem 0))
  have rank := Submodule.finrank_mono sub
  rw [finrank_span_eq_card ind,Fintype.card_fin,B.finrank_span_range_row] at rank
  exact (Nat.not_le_of_lt sing.2) (rank.trans (J.rank_submatrix_le ..))

private theorem midpointTranslated_dimension (S : Set (Vec k n)) (h : Vec k n) {d : ℕ}
    (size : dimAtMost S d) : dimAtMost {x | x+h ∈ S} d := by
  let P (i : Fin n) : Poly k (n+0) := X (i.castAdd 0) - C (h i)
  apply dimAtMost_of_affineDim_le
  apply (affineDim_mono (T:=parametrizedImage S P) ?_).trans
    ((parametrizedImage_dimension _ P).trans (by simpa using affineDim_le_of_dimAtMost size))
  intro x hx
  exact ⟨x+h,hx,Fin.elim0,funext fun i ↦ by simp [P]⟩

/-- All affine singular midpoints above a smooth shift are controlled by
its own Gauss fibre, its Hessian kernel and the singular cone of F.
The dimension is in the n original endpoint coordinates. -/
theorem midpointSingularChart_dimension [IsAlgClosed k] [NeZero (2:k)] [NeZero (3:k)]
    (hom : F.IsHomogeneous 3) (h : Vec k n) (smooth : gradientAt F h≠0) {d : ℕ}
    (sing : dimAtMost (singularCone F) d) (fibre : dimAtMost (cubicGaussDirection F (gradientAt F h)) d)
    (rank : n≤(hessian F h).rank+d) :
    dimAtMost {x | Fin.append (x+(2:k)⁻¹ • h) (1 : Vec k 1) ∈ singularCI (midpoint F h)} d := by
  let K := (hessian F h).mulVecLin
  have dims := K.finrank_range_add_finrank_ker
  rw [Module.finrank_fin_fun,show Module.finrank k K.range=(hessian F h).rank from Matrix.finrank_range_mulVecLin _] at dims
  have dkNat : Module.finrank k K.ker ≤ d := by omega
  have dk : dimAtMost (K.ker : Set (Vec k n)) d :=
    Or.inr ⟨Module.finrank k K.ker,subspace_affineDim K.ker,by exact_mod_cast dkNat⟩
  have other := dimAtMost_of_affineDim_le (unequalGradientEndpoints F h)
    ((unequalGradientEndpoints_le_gaussDirection hom h smooth).trans (affineDim_le_of_dimAtMost fibre))
  apply dimAtMost_subset _ (dimAtMost_union sing (dimAtMost_union (midpointTranslated_dimension _ h sing)
    (dimAtMost_union (midpointTranslated_dimension _ ((2:k)⁻¹ • h) dk) other)))
  intro x hx
  obtain ⟨onX,onZ,sx|sz|⟨a,nz,pair⟩⟩ := midpointSingularChart_endpoints hom h x hx
  · exact Or.inl ⟨onX,fun i ↦ congrFun sx i⟩
  · exact Or.inr (Or.inl ⟨onZ,fun i ↦ congrFun sz i⟩)
  by_cases eq : a=1
  · have same : gradientAt F (x+h)=gradientAt F x := by simpa [eq] using pair
    exact Or.inr (Or.inr (Or.inl (cubicEndpoint_equalMidpoint hom onX onZ same).2))
  · exact Or.inr (Or.inr (Or.inr ⟨onX,onZ,a,nz,eq,pair⟩))

end DimensionGrowth
