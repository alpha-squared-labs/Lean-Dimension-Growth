/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicSlices
public import DimensionGrowth.Proofs.Fourier.ScalarDilation.CenteredScalarPieces
public import DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.OppositeScalars.OppositePhysicalKernel
public import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularCubicParameters
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.BoundaryProjection
import DimensionGrowth.Proofs.ExponentialSums.GaussSums.CharacterSums

/-! The original nonopposite scalar kernel in the count using smooth cubic slices, including translated
cubic slices over arbitrary odd residue fields and all additive twists. -/

@[expose] public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k] {m s n : ℕ}

/-- Translation preserves degree and the leading cubic over a finite
field as a polynomial identity. -/
theorem affineTranslate_cubic_leading (v : Vec k m) (P : Poly k m) (deg : P.totalDegree=3) :
    (affineTranslate v P).totalDegree=3 ∧ homogeneousComponent 3 (affineTranslate v P)=homogeneousComponent 3 P := by
  let ι := algebraMap k (Alg k)
  have degree (G : Poly k m) : (map ι G).totalDegree=G.totalDegree := by
    simp only [totalDegree,support_map_of_injective _ ι.injective]
  have ext : (map ι P).totalDegree=3 := (degree P).trans deg
  constructor
  · rw [←degree,affineTranslate_map,affineTranslate_degree,ext]
  · apply (map_injective ι ι.injective)
    rw [boundary_map_homogeneousComponent,boundary_map_homogeneousComponent,affineTranslate_map]
    exact affineTranslate_cubicTop (ι ∘ v) ext

variable [Fintype k]

/-- For fixed complementary coordinates at the two endpoints, the
highest part in the original m summation variables is (a+r) times
the common smooth block. The estimate is uniform even at zero shift. -/
theorem shiftedSmoothCubic_complete (weil : Claim.smoothLeadingFormSum) (ψ : AddChar k ℂ) (nontriv : ψ≠1)
    (F : Poly k (m+s)) (hom : F.IsHomogeneous 3) (hc : Nat.Coprime 3 (ringChar k))
    (nonzero : freezeTrailing (0:Vec k s) F≠0) (smooth : singularCone (geometric (freezeTrailing (0:Vec k s) F))⊆{0})
    (d v : Vec k m) (z p : Vec k s) (a r : k) (regular : a+r≠0) :
    ‖∑ x : Vec k m,ψ (a*eval (Fin.append x z) F+r*eval (Fin.append (x+d) (z+p)) F+dot v x)‖≤
      (2:ℝ)^m*residueSize k^((m:ℝ)/2) := by
  let P := freezeTrailing z F
  let D := freezeTrailing (z+p) F
  let R := affineTranslate d D
  let T := freezeTrailing (0:Vec k s) F
  let σ := a+r
  let G := σ⁻¹ • (a • P + r • R + linForm v)
  obtain ⟨pd,_⟩ := cubicSlice_atInfinity F hom nonzero z
  obtain ⟨dd,_⟩ := cubicSlice_atInfinity F hom nonzero (z+p)
  obtain ⟨rd,rt⟩ := affineTranslate_cubic_leading d D dd
  have ptop : homogeneousComponent 3 P=T := (cubicSlice_leading F hom z).2
  have rtop : homogeneousComponent 3 R=T := rt.trans (cubicSlice_leading F hom (z+p)).2
  have lin : (linForm v).IsHomogeneous 1 := IsHomogeneous.sum _ _ _ (fun i _ ↦ (isHomogeneous_X k i).C_mul _)
  have ldeg : (linForm v).totalDegree<3 := lin.totalDegree_le.trans_lt (by decide)
  have upper : G.totalDegree≤3 := (totalDegree_smul_le ..).trans ((totalDegree_add ..).trans
    (max_le ((totalDegree_add ..).trans (max_le ((totalDegree_smul_le ..).trans pd.le)
      ((totalDegree_smul_le ..).trans rd.le))) ldeg.le))
  have top : homogeneousComponent 3 G=T := by
    simp only [G,map_smul,map_add,ptop,rtop,homogeneousComponent_eq_zero 3 _ ldeg,add_zero,←add_smul,smul_smul]
    rw [show a+r=σ from rfl,inv_mul_cancel₀ (show σ≠0 from regular),one_smul]
  have gd : G.totalDegree=3 := upper.antisymm (le_of_not_gt fun low ↦ nonzero
    (top.symm.trans (homogeneousComponent_eq_zero 3 _ low)))
  have form (x : Vec k m) : σ*eval x G =
      a*eval (Fin.append x z) F+r*eval (Fin.append (x+d) (z+p)) F+dot v x := by
    have linear : eval x (linForm v)=dot v x := by simp [linForm,dot]
    simp only [G,P,R,D,smul_eq_C_mul,map_add,map_mul,eval_C,affineTranslate_eval,eval_freezeTrailing,linear,
      ←mul_assoc,mul_inv_cancel₀ (show σ≠0 from regular),one_mul]
  have inf : atInfinity G=geometric T := by rw [atInfinity,gd,top]
  have bound := weil k m G (ψ.mulShift σ) (AddChar.IsPrimitive.of_ne_one nontriv regular) (by omega)
    (gd ▸ hc) (inf ▸ smooth)
  simpa only [phaseSum,Set.mem_univ,ite_true,AddChar.mulShift_apply,form,gd,Nat.reduceSub,Nat.cast_pow,
    Nat.cast_ofNat] using bound

/-- Nonzero and nonopposite original scalars at the two displayed
residue values, with their original normalization. -/
def nonoppositeScalarValues (ψ : AddChar k ℂ) (y z : k) : ℂ :=
  (Fintype.card k:ℂ)⁻¹^2*∑ a : k,∑ r : k, if a*r*(a+r)≠0 then ψ (a*y+r*z) else 0

def nonoppositePhysicalKernel (ψ : AddChar k ℂ) (F : Poly k n) (h x : Vec k n) : ℂ :=
  nonoppositeScalarValues ψ (eval x F) (eval (x+h) F)

theorem nonoppositeScalarValues_FT (ψ : AddChar k ℂ) (A B : Vec k m → k) (v : Vec k m) :
    singleFT ψ (fun x ↦ nonoppositeScalarValues ψ (A x) (B x)) v =
      (Fintype.card k:ℂ)⁻¹^2*∑ a : k,∑ r : k, if a*r*(a+r)≠0 then
        ∑ x : Vec k m,ψ (a*A x+r*B x+dot v x) else 0 := by
  let f (x : Vec k m) (a r : k) := if a*r*(a+r)≠0 then ψ (a*A x+r*B x+dot v x) else 0
  have val (x : Vec k m) : nonoppositeScalarValues ψ (A x) (B x)*ψ (dot v x)=
      (Fintype.card k:ℂ)⁻¹^2*∑ a : k,∑ r : k,f x a r := by
    rw [nonoppositeScalarValues,mul_assoc]
    simp only [Finset.sum_mul]
    apply congrArg _
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases ok : a*r*(a+r)≠0
    · simp only [f,ite_eq_left ok,AddChar.map_add_eq_mul]
    · simp only [f,ite_eq_right ok,zero_mul]
  simp only [singleFT,val,←Finset.mul_sum]
  apply congrArg _
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  by_cases ok : a*r*(a+r)≠0
  · simp only [f,ite_eq_left ok]
  · simp only [f,ite_eq_right ok,Finset.sum_const_zero]

theorem scalarPiece_nonopposite_physical (ψ : AddChar k ℂ) (F : Poly k n) (h l : Vec k n) :
    scalarPiece ψ F Set.univ (fun _ _ a r ↦ a*r*(a+r)≠0) h l=singleFT ψ (nonoppositePhysicalKernel ψ F h) l := by
  rw [show nonoppositePhysicalKernel ψ F h=(fun x ↦ nonoppositeScalarValues ψ (eval x F) (eval (x+h) F)) from rfl,
    nonoppositeScalarValues_FT,scalarPiece]
  apply congrArg _
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  by_cases ok : a*r*(a+r)≠0 <;> simp [phaseSum,appendMask,ok]

/-- The two physical kernels recover the original centered product
at each point before applying the number-field cutoff. -/
theorem centered_product_physical (ψ : AddChar k ℂ) (nontriv : ψ≠1) (F : Poly k n) (h x : Vec k n) :
    centered F Set.univ (x+h)*centered F Set.univ x=
      nonoppositePhysicalKernel ψ F h x+(oppositePhysicalKernel F h x:ℂ) := by
  let f (x : Vec k n) := centered F Set.univ (x+h)*centered F Set.univ x
  let g (x : Vec k n) := nonoppositePhysicalKernel ψ F h x+(oppositePhysicalKernel F h x:ℂ)
  have same (l : Vec k n) : singleFT ψ f l=singleFT ψ g l := by
    change correlationFT ψ (centered F Set.univ) h l=_
    rw [centeredCorrelation_scalarSplit ψ nontriv,scalarPiece_nonopposite_physical,
      scalarPiece_opposite_physical ψ nontriv]
    simp only [g,singleFT,appendMask,Set.mem_univ,and_self,ite_true,add_mul,Finset.sum_add_distrib]
  have left := finiteFourierCompletion ψ nontriv {x} id (fun _ ↦ 1) f
  have right := finiteFourierCompletion ψ nontriv {x} id (fun _ ↦ 1) g
  simp_rw [same] at left
  simpa using left.trans right.symm

/-- The two scalar sums cost at most Q² and are normalized by Q⁻².
This is the partial Fourier transform required by the smooth directions,
for every complementary point and every original displacement. -/
theorem shiftedSmoothCubic_nonoppositeFT (weil : Claim.smoothLeadingFormSum) (ψ : AddChar k ℂ) (nontriv : ψ≠1)
    (F : Poly k (m+s)) (hom : F.IsHomogeneous 3) (hc : Nat.Coprime 3 (ringChar k))
    (nonzero : freezeTrailing (0:Vec k s) F≠0) (smooth : singularCone (geometric (freezeTrailing (0:Vec k s) F))⊆{0})
    (d v : Vec k m) (z p : Vec k s) :
    ‖singleFT ψ (fun x ↦ nonoppositePhysicalKernel ψ F (Fin.append d p) (Fin.append x z)) v‖≤
      (2:ℝ)^m*residueSize k^((m:ℝ)/2) := by
  let X := (2:ℝ)^m*residueSize k^((m:ℝ)/2)
  have pos : 0≤X := mul_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  let term (a r : k) := if a*r*(a+r)≠0 then
    ∑ x : Vec k m,ψ (a*eval (Fin.append x z) F+r*eval (Fin.append (x+d) (z+p)) F+dot v x) else 0
  have major (a r : k) : ‖term a r‖≤X := by
    dsimp only [term]
    split_ifs with keep
    · exact shiftedSmoothCubic_complete weil ψ nontriv F hom hc nonzero smooth d v z p a r
        (fun opp ↦ keep (by rw [opp,mul_zero]))
    · simpa using pos
  have add (x : Vec k m) : Fin.append x z+Fin.append d p=Fin.append (x+d) (z+p) := by
    funext i; cases i using Fin.addCases <;> simp [-Fin.natAdd_eq_addNat]
  simp only [nonoppositePhysicalKernel,add]
  rw [nonoppositeScalarValues_FT,norm_mul,norm_pow,norm_inv,Complex.norm_natCast]
  let q : ℝ := Fintype.card k
  change q⁻¹^2*‖∑ a : k,∑ r : k,term a r‖≤X
  calc
    _ ≤ q⁻¹^2*(∑ _a : k,∑ _r : k,X) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      refine (norm_sum_le ..).trans (Finset.sum_le_sum fun a _ ↦ ?_)
      exact (norm_sum_le ..).trans (Finset.sum_le_sum fun r _ ↦ major a r)
    _ = X := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      change q⁻¹^2*(q*(q*X))=X
      field_simp [show q≠0 from Nat.cast_ne_zero.mpr Fintype.card_ne_zero]

end DimensionGrowth
