/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineFiniteFourHeavy
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceRadicalPencil
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceRegularPencilCount
import DimensionGrowth.Proofs.QuadraticForms.Geometry.NormalForms.InvariantRankTwo
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.ConjugateRadicalClassCount
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.AffineSliceCounts
import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.EllipticPencils.FiveTernarySquareFibreRanks
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicHessianMap
import Mathlib.Algebra.MvPolynomial.Funext

/-! Low-rank nonzero polar directions in a finite projective list.
Their quadratic cuts are proper on the original cubic. Outside those
cuts and the regular polar classes, construction of an actual short
nonvertex difference is impossible. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

@[expose] def finiteLowPolarCuts {k : Type} [Field k] {n : ℕ} (F : Poly k n)
    (U : Submodule k (Vec k n)) (c : ℝ) : Prop :=
  ∃ E : Finset (Poly k n),(E.card:ℝ)≤c ∧ (∀ q∈E,q.IsHomogeneous 2 ∧ q≠0) ∧
    ∀ h∈U,h∉vertex F → (hessian F h).rank≤2 →
      ∃ q∈E,∃ a : k,a≠0 ∧ polar F h=a • q

/-- A polar pencil with one member of effective rank at least three has
at most four exceptional projective members, uniformly over k. -/
theorem finiteLowPolarCuts_of_pencil {k : Type} [Field k] [CharZero k] {n : ℕ} {F : Poly k n}
    (hom : F.IsHomogeneous 3) (U : Submodule k (Vec k n)) (two : directionalRank F U=2)
    (regular : ∃ h∈U,3≤effective (polar F h)) : finiteLowPolarCuts F U 4 := by
  obtain ⟨E,card,good,all⟩ := smallRadical_exceptionalQuadrics hom U two regular
  refine ⟨E,by exact_mod_cast card,good,?_⟩
  intro h hh nz low
  apply (all h hh nz).resolve_left
  rw [←quadricHessian_rank_effective (cubicPolar_homogeneous hom h)]
  rw [←cubicHessianMap_apply hom] at low
  change (quadricHessian k n (polar F h)).rank≤2 at low
  omega

private theorem finiteLowPolarCuts_box (K : Type) [Field K] [NumberField K] (n m : ℕ)
    (D t ε : ℝ) (dp : 0<D) (tp : 0≤t) (ep : 0<ε) :
    ∃ C>(0:ℝ),∀ (F : Poly K n) (U : Submodule K (Vec K n)) (B : ℝ),geoForm 3 F → 2≤B →
      shortFree F ((2:ℝ)^finrank ℚ K*B) → finrank K U+m=n → (U:Set _)⊆singularCone F →
      planeHeight U≤D*B^((n:ℝ)-m-2) → finiteLowPolarCuts F U t →
      CardBound (zeroBox F B) (C*B^((n:ℝ)-2+ε)) := by
  classical
  obtain ⟨a,ap,classes⟩ := smallRadical_quotientClasses K n m
  obtain ⟨c,cp,reg⟩ := regularPolarClass_count K n ε ep
  obtain ⟨g,gp,cut⟩ := cubicQuadric_zeroBox K n
  refine ⟨a*D+t*g+c,by positivity,?_⟩
  rintro F U B geo two free dim sing height ⟨E,card,good,all⟩
  have bo : 1≤B := by linarith
  have bp := zero_lt_one.trans_le bo
  let X := zeroBox F B
  let bad := {p∈X | ∃ q∈E,eval p q=0}
  let lone := {p∈X | p∉bad ∧ p∉regularPolarClassPoints F U X}
  have cuts : CardBound bad (t*(g*B^((n:ℝ)-2))) := by
    apply cardBound_of_set_cover (I:=(E:Set (Poly K n))) (a:=t)
      ⟨E.finite_toSet,by rwa [Set.ncard_coe_finset]⟩ bad (fun q ↦ {p∈X | eval p q.val=0})
    · rintro p ⟨hp,q,hq,z⟩;exact ⟨⟨q,hq⟩,hp,z⟩
    · positivity
    · exact fun q ↦ cut F _ B geo (good _ q.property).1 (good _ q.property).2 bo
  have maps : Set.MapsTo U.mkQ lone (U.mkQ '' integralBox K n B) :=
    fun p hp ↦ Set.mem_image_of_mem _ hp.1.1
  have inj : Set.InjOn U.mkQ lone := by
    rintro x hx y hy pair
    have diff : y-x∈U := (Submodule.Quotient.mk_eq_zero U).mp ((map_sub U.mkQ y x).trans (sub_eq_zero.mpr pair.symm))
    have actual : y-x∈quotientFibreSpan U X x := Submodule.subset_span ⟨y,⟨hy.1,pair.symm⟩,rfl⟩
    have low : (hessian F (y-x)).rank≤2 := by
      by_contra! high;exact hx.2.2 ⟨hx.1,y-x,actual,high⟩
    by_cases vertex : y-x∈vertex F
    · exact (sub_eq_zero.mp (free _ ⟨vertex,integralDifference_mem bp.le hy.1.1 hx.1.1⟩)).symm
    obtain ⟨q,hq,s,ns,eq⟩ := all _ diff vertex low
    have z := smallRadical_actualPolar geo.1 hy.1.2 hx.1.2 (sing diff)
    rw [eq,smul_eq_C_mul,map_mul,eval_C] at z
    exact False.elim (hx.2.1 ⟨hx.1,q,hq,(mul_eq_zero.mp z).resolve_left ns⟩)
  have image := classes U B dim bo
  have singles : CardBound lone ((a*D)*B^((n:ℝ)-2)) := by
    refine ⟨Set.Finite.of_injOn maps inj image.1,(Nat.cast_le.mpr (Set.ncard_le_ncard_of_injOn _ maps inj image.1)).trans (image.2.trans ?_)⟩
    calc a*planeHeight U*B^m ≤ a*(D*B^((n:ℝ)-m-2))*B^m := by gcongr
         _ = _ := by rw [←Real.rpow_natCast B m,show (n:ℝ)-2=((n:ℝ)-m-2)+m by ring,Real.rpow_add bp];ring
  have regular := reg F U B X geo.1 sing two (fun _ h ↦ h)
  have bound := ((singles.union cuts).union regular).subset (S:=X) (by
    intro x hx
    by_cases r : x∈regularPolarClassPoints F U X
    · exact Or.inr r
    by_cases b : x∈bad
    · exact Or.inl (Or.inr b)
    exact Or.inl (Or.inl ⟨hx,b,r⟩))
  apply bound.weaken
  have up := Real.rpow_le_rpow_of_exponent_le bo (le_add_of_nonneg_right (a:=(n:ℝ)-2) ep.le)
  rw [add_mul,add_mul,mul_assoc t g]
  gcongr

/-- A uniform original projective count for a finite list of low-rank
polar directions. The allowed singular-space height is B^(n−m−2). -/
theorem finiteLowPolarCuts_projective (K : Type) [Field K] [NumberField K] (n m : ℕ)
    (room : m+2≤n) (D t : ℝ) (unit : 1≤D) (tp : 0≤t) :
    ∃ M≥(1:ℝ),withEpsilon K n (fun F B ↦ shortFree F (M*B) ∧ ∃ U : Submodule K (Vec K n),
      finrank K U+m=n ∧ (U:Set _)⊆singularCone F ∧ planeHeight U≤D*B^((n:ℝ)-m-2) ∧ finiteLowPolarCuts F U t) := by
  let : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  let I := LinearEquiv.refl K (Vec K n)
  obtain ⟨R,ro,project⟩ := projectiveBoxInCoordinates I
  let c := (2:ℝ)^finrank ℚ K
  have co : 1≤c := one_le_pow₀ (by norm_num)
  have dp := zero_lt_one.trans_le unit
  refine ⟨c*R,one_le_mul_of_one_le_of_one_le co ro,fun ε ep ↦ ?_⟩
  obtain ⟨C,cp,count⟩ := finiteLowPolarCuts_box K n m D t ε dp tp ep
  have rp := zero_lt_one.trans_le ro
  refine ⟨C*R^((n:ℝ)-2+ε),mul_pos cp (Real.rpow_pos_of_pos rp _),?_⟩
  rintro F geo B two ⟨free,U,dim,sing,ht,list⟩
  have bp : 0<B := by linarith
  have grow : B≤R*B := le_mul_of_one_le_left bp.le ro
  have size : (m:ℝ)+2≤n := by exact_mod_cast room
  have raw := count F U (R*B) geo (two.trans grow) (by simpa [c,mul_assoc] using free) dim sing
    (ht.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow bp.le grow (by linarith)) dp.le)) list
  have points := project F geo.1 B (by linarith)
  rw [show linearPullback I.toLinearMap F=F from MvPolynomial.funext fun x ↦ eval_linearPullback _ x F] at points
  exact ⟨atHeight_finite _ _,(Nat.cast_le.mpr points).trans (raw.2.trans_eq (by rw [Real.mul_rpow rp.le bp.le,←mul_assoc]))⟩

end DimensionGrowth
