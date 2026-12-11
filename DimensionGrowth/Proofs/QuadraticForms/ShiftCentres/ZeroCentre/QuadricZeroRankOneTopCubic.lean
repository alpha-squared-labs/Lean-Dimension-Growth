/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroRankOneConicBound
import DimensionGrowth.Proofs.EtaleCohomology.Curves.Coverings.DenominatorPoles
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularCubicParameters
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Hyperplanes.TangentCubicPlanes
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.Hypersurface
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.PlaneHeightSum

/-! The simultaneous vanishing of the radial and ratio frequencies at a
nonzero output is controlled by a homogeneous binary cubic. -/

@[expose] public noncomputable section
open MvPolynomial Module Matrix
open scoped Classical
namespace DimensionGrowth
variable {k : Type} [Field k] [NeZero (2:k)] {n : ℕ}
/-- The coefficient extracted by the symmetric difference is the derivative
at h in direction g, in every characteristic different from two. -/
theorem quadricZeroLine_mixed_gradient (F : Poly k n) (hom : F.IsHomogeneous 3) (g h : Vec k n) :
    eval h (quadricZeroLineMixedPolynomial F g)=dot g (gradientAt F h) := by
  let J := Fintype.linearCombination k ![g,h]
  have image (a b : k) : J ![a,b]=a • g+b • h := by
    simp [J,Fintype.linearCombination_apply,Fin.sum_univ_two]
  let H := linearPullback J F
  obtain ⟨P,_,repr,_⟩ := binaryForm_univariate H (homogeneous_linearPullback J hom)
  have val (a b : k) : eval (a • g+b • h) F =
      P.coeff 3*a^3+P.coeff 2*a^2*b+P.coeff 1*a*b^2+P.coeff 0*b^3 := by
    rw [←image,←eval_linearPullback,← show P.homogenize 3=linearPullback J F from repr]
    simp [Polynomial.homogenize,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ,
      eval_monomial,Finsupp.prod_fintype,Fin.prod_univ_two]
    ring
  have mixed : eval h (quadricZeroLineMixedPolynomial F g)=P.coeff 1 := by
    have plus := val 1 1
    have minus := val (-1) 1
    have top := val 1 0
    simp only [one_smul,zero_smul,neg_smul,add_zero,zero_pow,one_pow,mul_one,neg_one_sq,
      mul_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true] at plus minus top
    simp only [quadricZeroLineMixedPolynomial,map_sub,map_mul,eval_C,affineTranslate_eval]
    rw [add_comm h g,add_comm h (-g)]
    field_simp [NeZero.ne (2:k)]
    linear_combination plus-minus-2*top
  let e : Vec k 2 := Pi.single 0 1
  have je : J e=g := by simp [e,J,Fintype.linearCombination_apply,Pi.single_apply]
  have dH : pderiv 0 H=linearPullback J (polar F g) := by
    have chain := polar_linearPullback J F e
    rw [je] at chain
    simpa [H,polar,e,Fin.sum_univ_two,Pi.single_apply] using chain
  have der : eval ![(0:k),1] (pderiv 0 H)=P.coeff 1 := by
    rw [←repr]
    simp [Polynomial.homogenize,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ,
      pderiv_monomial,eval_monomial,Finsupp.prod_fintype,Fin.prod_univ_two]
  rw [dH,eval_linearPullback,image,zero_smul,one_smul,zero_add,eval_polar_eq_dot_gradient] at der
  exact mixed.trans der.symm

variable {N : ℕ}

def quadricConicDirectionMap (k : Type) [Field k] (N : ℕ) : Vec k 2 →ₗ[k] Vec k (N+3) where
  toFun := quadricZeroLineDirection N
  map_add' g t := by
    funext i
    cases i using Fin.addCases <;> simp [quadricZeroLineDirection,-Fin.natAdd_eq_addNat]
  map_smul' s g := by
    funext i
    cases i using Fin.addCases <;> simp [quadricZeroLineDirection,-Fin.natAdd_eq_addNat]

/-- Multiplying the actual radial frequency by b(g) clears its denominator
and gives this cubic on the full binary projective line. -/
def quadricConicTopCubic (F : Poly k (N+3)) (b : Poly k 2) (h w : Vec k (N+3)) (u μ : k) : Poly k 2 :=
  C (u*μ)*linearPullback (quadricConicDirectionMap k N) F+
    (linForm (Fin.tail (back (m:=N) w))+
      C u*linForm (Fin.tail (back (m:=N) (gradientAt F h))))*b

omit [NeZero (2:k)] in
theorem quadricConic_topCubic_homogeneous {F : Poly k (N+3)} (cubic : F.IsHomogeneous 3)
    {b : Poly k 2} (quad : b.IsHomogeneous 2) (h w : Vec k (N+3)) (u μ : k) :
    (quadricConicTopCubic F b h w u μ).IsHomogeneous 3 := by
  have linear (t : Vec k 2) : (linForm t).IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ 1 fun i _ ↦ (isHomogeneous_X k i).C_mul _
  exact ((homogeneous_linearPullback _ cubic).C_mul _).add
    (((linear _).add ((linear _).C_mul _)).mul quad)

omit [NeZero (2:k)] in
private theorem directionDot (w : Vec k (N+3)) (g : Vec k 2) :
    dot w (quadricZeroLineDirection N g)=dot (Fin.tail (back (m:=N) w)) g := by
  have head : dot (back (m:=N) w) (flagTailLift g)=back (m:=N) w 0*0+dot (Fin.tail (back (m:=N) w)) g :=
    Fin.sum_univ_succ _
  have value : dot w (Fin.append 0 (flagTailLift g))=dot (back (m:=N) w) (flagTailLift g) := by
    simp [dot,back,Fin.sum_univ_add,-Fin.natAdd_eq_addNat]
  exact value.trans (by simpa only [mul_zero,zero_add] using head)

theorem quadricConic_topCubic_value {F : Poly k (N+3)} (cubic : F.IsHomogeneous 3)
    (b : Poly k 2) (h w : Vec k (N+3)) (u μ : k) (g : Vec k 2) (ng : eval g b≠0) :
    eval g (quadricConicTopCubic F b h w u μ) =
      quadricConicRadialFrequency F b h w u μ g * eval g b := by
  let q := quadricZeroLineDirection N g
  have form (a : Vec k 2) : eval g (linForm a) = dot a g := by simp [linForm,dot]
  have pull : eval g (linearPullback (quadricConicDirectionMap k N) F)=eval q F := eval_linearPullback ..
  have grad : dot q (gradientAt F h)=dot (gradientAt F h) q := dotProduct_comm ..
  simp only [quadricConicTopCubic,map_add,map_mul,eval_C,form,pull,quadricConicRadialFrequency,
    quadricZeroLine_mixed_gradient F cubic,←directionDot]
  change u*μ*eval q F+(dot w q+u*dot (gradientAt F h) q)*eval g b =
    (u*μ*eval q F/eval g b+dot w q+u*dot q (gradientAt F h))*eval g b
  rw [grad]
  field_simp [ng]
  ring

omit [NeZero (2:k)] in
/-- At a fixed displacement, tangential frequency and level, a zero cubic
and zero ratio coefficient pick at most one original normal frequency. -/
theorem quadricConic_exceptional_twist_unique (F : Poly k (N+3)) (b : Poly k 2) (nb : b≠0)
    (d v : Vec k N) (p : Vec k 3) (hp : p 0≠0) (u μ : k) (l l' : Vec k 3)
    (first : quadricConicTopCubic F b (Fin.append d p) (Fin.append v l) u μ=0 ∧
      dot (Fin.append v l) (Fin.append d p)+2*u*eval (Fin.append d p) F=0)
    (second : quadricConicTopCubic F b (Fin.append d p) (Fin.append v l') u μ=0 ∧
      dot (Fin.append v l') (Fin.append d p)+2*u*eval (Fin.append d p) F=0) : l=l' := by
  have bc (z : Vec k 3) : back (m:=N) (Fin.append v z)=z := funext fun i ↦ Fin.append_right ..
  have eq := first.1.trans second.1.symm
  simp only [quadricConicTopCubic,bc,add_right_inj,mul_left_inj' nb,add_left_inj] at eq
  have tails : Fin.tail l=Fin.tail l' := by
    funext i
    simpa [pderiv_linForm] using congrArg (fun f : Poly k 2 ↦ (pderiv i f).coeff 0) eq
  have line (z : Vec k 3) : dot (Fin.append v z) (Fin.append d p)=dot v d+dot z p := by
    simp [dot,Fin.sum_univ_add,-Fin.natAdd_eq_addNat]
  have dots : dot l p=dot l' p := by
    have eq' := first.2.trans second.2.symm
    simpa only [line,add_left_inj,add_right_inj] using eq'
  exact (quadricZeroCentreTwistEquiv p hp).injective (Prod.ext tails (congrArg Neg.neg dots))

theorem quadricConic_topDirections_card [Fintype k] {F : Poly k (N+3)} (cubic : F.IsHomogeneous 3)
    {b : Poly k 2} (quad : b.IsHomogeneous 2) (h w : Vec k (N+3)) (u μ : k)
    (ordinary : quadricConicTopCubic F b h w u μ≠0 ∨ dot w h+2*u*eval h F≠0) :
    (quadricConicTopDirections F b h w u μ).card ≤ 3 := by
  classical
  let P := quadricConicTopCubic F b h w u μ
  let S := quadricConicTopDirections F b h w u μ
  rcases ordinary with nz | no
  · obtain ⟨fin,cap⟩ := zeroDimensional_pointCount _ (hypersurface_dimDegree (d:=0)
      (quadricConic_topCubic_homogeneous cubic quad h w u μ) nz (by decide))
    rw [idealPoints_span_form] at fin cap
    have sub : (↑S : Set (Point k 2)) ⊆ hypersurface P := by
      intro γ hγ
      obtain ⟨inside,radial,_⟩ := Finset.mem_filter.mp (show γ∈quadricConicTopDirections F b h w u μ from hγ)
      change eval γ.rep P=0
      rw [show P=quadricConicTopCubic F b h w u μ from rfl,
        quadricConic_topCubic_value cubic b h w u μ γ.rep ((Set.Finite.mem_toFinset _).mp inside),radial,zero_mul]
    simpa using (Set.ncard_le_ncard sub fin).trans cap
  · have empty : S=∅ := Finset.eq_empty_iff_forall_notMem.mpr fun γ hγ ↦
      no (neg_eq_zero.mp (Finset.mem_filter.mp (show γ∈quadricConicTopDirections F b h w u μ from hγ)).2.2)
    change S.card≤3
    simp [empty]

end DimensionGrowth
