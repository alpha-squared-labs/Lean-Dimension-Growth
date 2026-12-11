/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.BinaryCubics.CubicRatioTransversePlane
import all DimensionGrowth.Proofs.Fourier.CubicRatio.BinaryCubics.CubicRatioSingularDirection
public import DimensionGrowth.Proofs.Fourier.CubicRatio.BinaryCubics.CubicRatioSecondMoment
import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Boundary.WeilUniversalBoundarySmooth
import DimensionGrowth.Proofs.ExponentialSums.PolynomialPhases.ShiftedSmoothCubicSums
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.QuotientBoxIntersection

/-! The full pointwise assertion of the cubic ratio lemma. The
translations of a ground-field transverse plane all have the same
smooth binary cubic at infinity. The singular-direction projection
treats the complementary case with a rational singular point. -/

public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth
variable {k : Type} [Field k] [Fintype k]

private theorem transverseSliceBound (P : Poly k 3) (hom : P.IsHomogeneous 3) (s : Vec k 2)
    (nz : linearPullback (cubicRatioPlane s) P ≠ 0)
    (smooth : singularCone (geometric (linearPullback (cubicRatioPlane s) P)) ⊆ {0})
    (ψ : AddChar k ℂ) (nt : ψ≠1) (pc : Nat.Coprime 3 (ringChar k))
    (t : k) (ht : t≠0) (l : Vec k 3) (h : Vec k 3) :
    ‖∑ x : Vec k 2, ψ (t*eval (cubicRatioPlane s x+h) P+dot l (cubicRatioPlane s x+h))‖ ≤
      4 * residueSize k := by
  classical
  let L := cubicRatioPlane s
  let H := linearPullback L P
  let F := linearPullback L (affineTranslate h P)
  let v : Vec k 2 := ![l 0+s 0*l 2,l 1+s 1*l 2]
  let V := t⁻¹ • linForm v
  let G := F+V
  have pn : P≠0 := fun eq ↦ nz (by rw [eq,map_zero])
  have pd := hom.totalDegree pn
  obtain ⟨dg,tr⟩ := affineTranslate_cubic_leading h P pd
  have top : homogeneousComponent 3 F = H := by
    rw [show F = _ from rfl,linearPullback_homogeneousComponent,tr,homogeneousComponent_eq_self hom]
  have lin : (linForm v).IsHomogeneous 1 := IsHomogeneous.sum _ _ _ (fun i _ ↦ (isHomogeneous_X k i).C_mul _)
  have vd : V.totalDegree < 3 := (totalDegree_smul_le ..).trans_lt (lin.totalDegree_le.trans_lt (by decide))
  have upper : G.totalDegree ≤ 3 := (totalDegree_add ..).trans
    (max_le ((linearPullback_totalDegree_le ..).trans dg.le) vd.le)
  have gtop : homogeneousComponent 3 G = H := by
    rw [show G = F+V from rfl,map_add,top,homogeneousComponent_eq_zero 3 _ vd,add_zero]
  have gd : G.totalDegree=3 := upper.antisymm (le_of_not_gt fun low ↦ nz
    (gtop.symm.trans (homogeneousComponent_eq_zero 3 _ low)))
  have inf : atInfinity G = geometric H := by rw [atInfinity,gd,gtop]
  have dt (x : Vec k 2) : dot l (L x+h) = dot v x + dot l h := by
    change l ⬝ᵥ (L x+h) = _
    rw [dotProduct_add]; congr 1
    rw [show L x = _ from cubicRatioPlane_apply s x]
    change dot l ![x 0,x 1,s 0*x 0+s 1*x 1] = dot v x
    simp [dot,v,Fin.sum_univ_three,Fin.sum_univ_two]
    ring
  have value (x : Vec k 2) : t*eval x G = t*eval (L x+h) P+dot v x := by
    rw [show G = F+V from rfl,map_add,mul_add,show F = _ from rfl,eval_linearPullback,affineTranslate_eval]
    change _ + t*eval x (t⁻¹ • linForm v) = _
    simp [smul_eq_C_mul,linForm,dot,mul_add,←mul_assoc,ht]
  have split (x : Vec k 2) : ψ (t*eval (L x+h) P+dot l (L x+h)) =
      (ψ.mulShift t) (eval x G)*ψ (dot l h) := by
    rw [AddChar.mulShift_apply,value,dt,←ψ.map_add_eq_mul,add_assoc]
  have bound := WeilDeformation.smoothLeadingFormSum_proved k 2 G (ψ.mulShift t) ((AddChar.IsPrimitive.of_ne_one nt) ht)
    (by omega) (gd ▸ pc) (inf ▸ smooth)
  change ‖∑ x : Vec k 2, ψ (t*eval (L x+h) P+dot l (L x+h))‖ ≤ _
  simp_rw [split,←Finset.sum_mul]
  rw [norm_mul,AddChar.norm_apply,mul_one]
  norm_num [phaseSum,gd] at bound ⊢
  exact bound

private theorem ternarySlices (P : Poly k 3) (hom : P.IsHomogeneous 3) (s : Vec k 2)
    (nz : linearPullback (cubicRatioPlane s) P ≠ 0)
    (sm : singularCone (geometric (linearPullback (cubicRatioPlane s) P)) ⊆ {0})
    (ψ : AddChar k ℂ) (nt : ψ≠1) (pc : Nat.Coprime 3 (ringChar k))
    (t : k) (ht : t≠0) (l : Vec k 3) :
    ‖∑ x : Vec k 3, ψ (t*eval x P+dot l x)‖ ≤ 4*residueSize k^2 := by
  let e : k × Vec k 2 ≃ Vec k 3 :=
    { toFun := fun z ↦ cubicRatioPlane s z.2 + ![0,0,z.1]
      invFun := fun x ↦ (x 2-(s 0*x 0+s 1*x 1),![x 0,x 1])
      left_inv := by
        rintro ⟨z,x⟩
        dsimp only; rw [cubicRatioPlane_apply]; apply Prod.ext
        · simp
        · funext i; fin_cases i <;> simp
      right_inv := by
        intro x
        dsimp only; rw [cubicRatioPlane_apply]; funext i
        fin_cases i <;> simp }
  rw [←e.sum_comp,Fintype.sum_prod_type]
  calc
    _ ≤ ∑ z : k, ‖∑ x : Vec k 2, ψ (t*eval (cubicRatioPlane s x+![0,0,z]) P+dot l (cubicRatioPlane s x+![0,0,z]))‖ :=
      norm_sum_le ..
    _ ≤ ∑ _z : k, 4*residueSize k := Finset.sum_le_sum fun z _ ↦ transverseSliceBound P hom s nz sm ψ nt pc t ht l _
    _ = _ := by simp [residueSize,nsmul_eq_mul]; ring

/-- Uniform pointwise estimate over the original m+1 frequencies of
`Claim.cubicRatio`. The characteristic threshold is 4 and the absolute constant is 8. -/
theorem cubicRatio_pointwise {m : ℕ} (arity : m=2 ∨ m=3) (large : 4 < ringChar k) (P : Poly k m)
    (hom : P.IsHomogeneous 3) (sq : Squarefree (geometric P)) (eff : effective P=m)
    (U : k) (hu : U≠0) (ψ : AddChar k ℂ) (nt : ψ≠1) (z : Vec k (m+1)) :
    ‖extensionSum (ratioPhase P U) (Algebra.ofId k (Alg k)) ψ z‖ ≤ 8 * residueSize k^m := by
  have pc : Nat.Coprime 3 (ringChar k) :=
    ((CharP.char_is_prime k (ringChar k)).coprime_iff_not_dvd.mpr fun dv ↦
      (show 3 < ringChar k by omega).not_ge (Nat.le_of_dvd (by decide) dv)).symm
  rcases arity with rfl|rfl
  · exact cubicRatio_binaryPointwise P hom sq pc U hu ψ nt z
  have nonzero (n : ℕ) (pos : 0<n) (small : n≤3) : (n:k)≠0 := fun zero ↦
    (small.trans_lt (show 3<ringChar k by omega)).not_ge (Nat.le_of_dvd pos ((ringChar.spec k n).mp zero))
  let : NeZero (2:k) := ⟨nonzero 2 (by decide) (by decide)⟩
  let : NeZero (3:k) := ⟨nonzero 3 (by decide) (by decide)⟩
  have q0 : 0 ≤ residueSize k := Nat.cast_nonneg _
  by_cases singular : ∃ v : Vec k 3, v ≠ 0 ∧ v ∈ singularCone P
  · apply (cubicRatio_rationalSingularPointwise P hom eff singular U hu ψ nt z).trans
    gcongr; norm_num
  have regular : singularCone P ⊆ {0} := fun v mem ↦ by_contra fun nz ↦ singular ⟨v,nz,mem⟩
  have card : 4 < Fintype.card k := large.trans_le (Nat.le_of_dvd Fintype.card_pos
    ((ringChar.spec k _).mp (Nat.cast_card_eq_zero k)))
  obtain ⟨s,nz,sm⟩ := cubicRatio_transversePlane card P hom regular
  rw [ternaryRatioTrace]
  let V := quadricZeroCentreRatios k
  let t (r : k) := U/(r*(1-r))
  let l := Fin.init z
  let κ := z (Fin.last 3)
  calc
    _ ≤ ∑ r ∈ V, ‖(∑ x : Vec k 3, ψ (t r*eval x P+dot l x))*ψ (-(κ*r))‖ := norm_sum_le ..
    _ ≤ ∑ _r ∈ V, 4*residueSize k^2 := by
      apply Finset.sum_le_sum
      intro r hr
      obtain ⟨n0,n1⟩ := (Finset.mem_filter.mp hr).2
      rw [norm_mul,AddChar.norm_apply,mul_one]
      exact ternarySlices P hom s nz sm ψ nt pc _ (div_ne_zero hu (mul_ne_zero n0 (sub_ne_zero.mpr n1.symm))) l
    _ ≤ residueSize k * (4*residueSize k^2) := by
      rw [Finset.sum_const,nsmul_eq_mul]
      gcongr
      change (V.card:ℝ) ≤ Fintype.card k
      exact_mod_cast Finset.card_le_univ V
    _ ≤ _ := by nlinarith [pow_nonneg q0 3]

end DimensionGrowth
