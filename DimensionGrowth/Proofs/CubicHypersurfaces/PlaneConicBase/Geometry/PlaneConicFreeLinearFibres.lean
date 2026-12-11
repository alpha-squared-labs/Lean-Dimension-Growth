/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FiveOutputs.PlaneConicFiveFreeSection
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.IndependentInvariantDirections
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.IndependentSmallCubicBases
import DimensionGrowth.Proofs.Arithmetic.Heights.CoefficientHeights.IndependentStrongCutoff
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.AffineSliceCounts
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.DimensionGrowthOfShortFreeCubics
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.BoxesAndGrid
import DimensionGrowth.Proofs.Arithmetic.Divisibility.FlagDivisibility
import Mathlib.Algebra.MvPolynomial.Funext

/-! Along the four free coefficient directions the cubic is affine linear.
The rank-zero case of `Claim.twoShortDirections` requires the product of the first two minima,
giving the exponent one half for the height of the descended free space. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

private theorem conicFree_pairMinima (K : Type) [Field K] [NumberField K] (n : ℕ)
    (A : ℝ) (one : 1≤A) : ∃ C≥(1:ℝ),∀ (E : Submodule K (Vec K n)) (B : ℝ),
      2≤finrank K E → 0≤B → planeHeight E≤A*B^((finrank K E:ℝ)/2) →
      ∃ D≤E,finrank K D=2 ∧ relMinimum D 1*relMinimum D 2≤C*B ∧ relMinimum D 2≤C*B := by
  obtain ⟨c,hc,minima⟩ := latticeMinima K n
  let m := c*A
  have hm : 1≤m := one_le_mul_of_one_le_of_one_le hc one
  refine ⟨4*m,by linarith,?_⟩
  intro E B dim bp height
  have rank : finrank K E=2+(finrank K E-2) := by omega
  have raw := minimaPrefix_pow_le E rank
  rw [←rank] at raw
  have budget := (minima E).2.1.trans (mul_le_mul_of_nonneg_left height (zero_le_one.trans hc))
  rw [←mul_assoc] at budget
  have pair : (∏ i : Fin 2,relMinimum E (i.val+1))≤m*B := by
    apply le_of_pow_le_pow_left₀ (show finrank K E≠0 by omega) (mul_nonneg (zero_le_one.trans hm) bp)
    refine raw.trans ((pow_le_pow_left₀ (Finset.prod_nonneg fun i _ ↦ zero_le_one.trans (relMinimum_one_le E (by omega) i.isLt)) budget 2).trans ?_)
    have ex : (B^((finrank K E:ℝ)/2))^2=B^finrank K E := by
      rw [←Real.rpow_mul_natCast bp]
      push_cast
      rw [div_mul_cancel₀ _ (by norm_num),Real.rpow_natCast]
    change (m*B^((finrank K E:ℝ)/2))^2≤(m*B)^finrank K E
    rw [mul_pow m _ 2,ex,mul_pow m B (finrank K E)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hm dim) (pow_nonneg bp _)
  simp [Fin.prod_univ_succ] at pair
  obtain ⟨D,inside,rankD,first,last⟩ := firstTwoMinimaPlane E dim
  have dp := relMinimum_one_le D le_rfl (by omega)
  have dq := relMinimum_one_le D (by decide : 1≤2) (by omega)
  have both : relMinimum D 1*relMinimum D 2≤4*m*B := calc
    _ ≤ (2*relMinimum E 1)*(2*relMinimum E 2) := mul_le_mul first last (zero_le_one.trans dq) ((zero_le_one.trans dp).trans first)
    _ = 4*(relMinimum E 1*relMinimum E 2) := by ring
    _ ≤ _ := by linarith
  exact ⟨D,inside,rankD,both,(le_mul_of_one_le_left (zero_le_one.trans dq) dp).trans both⟩

private theorem conicFree_difference {K : Type} [Field K] {n : ℕ} (F : Poly K n)
    (E : Submodule K (Vec K n)) (rat : rationalPlaneConicFiveFree F E)
    (x u v : Vec K n) (hu : u∈E) (hv : v∈E) :
    eval ((x+v)+u) F-eval (x+v) F=eval (x+u) F-eval x F := by
  obtain ⟨A,G,L,_,form,free⟩ := rat
  let φ := algebraMap K (Alg K)
  let ex := extendVec (n:=n) φ
  have normal (w : Vec K n) (hw : w∈E) : (L (ex w)).2=0 := ((free _).mp (Submodule.subset_span ⟨w,hw,rfl⟩)).2
  have diff (p : Vec (Alg K) n) : eval (p+ex u) (geometric F)-eval p (geometric F)=
      (L (ex u)).1 ⬝ᵥ planeConicFiveValues A (L p).2 := by
    rw [form,form,map_add,Prod.snd_add,Prod.fst_add,normal u hu,add_zero]
    change ((L p).1+(L (ex u)).1) ⬝ᵥ _+_-((L p).1 ⬝ᵥ _+_)=_
    rw [add_dotProduct]
    ring
  have add (z w : Vec K n) : ex (z+w)=ex z+ex w := funext fun i ↦ φ.map_add _ _
  have val (z : Vec K n) : φ (eval z F)=eval (ex z) (geometric F) := MvPolynomial.map_eval φ z F
  apply φ.injective
  simp only [map_sub,val,add,diff,map_add,Prod.snd_add,normal v hv,add_zero]

/-- The rank-zero two-direction bound for any invariant section whose
second differences in the indicated subspace vanish identically. -/
theorem linearSection_pair_zeroBox (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 9≤n)
    (A ε : ℝ) (one : 1≤A) (ep : 0<ε) :
    ∃ C>(0:ℝ),∀ (F : Poly K n) (H E : Submodule K (Vec K n)) (B : ℝ), geoForm 3 F →
      ¬singularCodim F 1 → 2≤B → coeffHeight F≤B → shortFree F B →
      invariantSection F H E → 2≤finrank K E → planeHeight E≤A*B^((finrank K E:ℝ)/2) →
      (∀ x u v,u∈E → v∈E → eval ((x+v)+u) F-eval (x+v) F=eval (x+u) F-eval x F) →
      CardBound (zeroBox F B) (C*B^((n:ℝ)-2+ε)) := by
  obtain ⟨c,hc,choose⟩ := conicFree_pairMinima K n A one
  obtain ⟨C,cp,count⟩ := twoShortDirections_rankZero latticeMinima divisibilityOnFlag K n (by omega) c ε hc ep
  refine ⟨C,cp,?_⟩
  intro F H E B geo singular two coeff short inv dim height diff
  have large : 1≤B := by linarith
  obtain ⟨D,sub,rank,prod,width⟩ := choose E B dim (zero_le_one.trans large) height
  obtain ⟨a,na,ker,_⟩ := hyperplane_normal_height H inv.1
  obtain ⟨L,hL⟩ := invariantSection_polarFactorMap geo.1 inv a na ker
  let T := L.comp (Submodule.inclusion sub)
  have fact (u : D) : polar F u=linForm a*linForm (T u) := hL (Submodule.inclusion sub u)
  have upper : B≤c*B^c := calc
    _ ≤ B^c := (Real.rpow_one B).symm.le.trans (Real.rpow_le_rpow_of_exponent_le large hc)
    _ ≤ _ := le_mul_of_one_le_left (Real.rpow_nonneg (zero_le_one.trans large) _) hc
  apply count F H E D a T B geo singular two (coeff.trans upper) inv short sub rank prod width ker fact
  intro u v hv
  obtain ⟨i,ni⟩ := Function.ne_iff.mp na
  let x : Vec K n := Pi.single i 1
  have nx : a ⬝ᵥ x≠0 := by simpa [x] using ni
  have on (y : Vec K n) (hy : y∈D) : a ⬝ᵥ y=0 :=
    show y∈(dotProductEquiv K _ a).ker from ker.symm ▸ inv.2.1 (sub hy)
  have here := invariantPolar_lineDifference F u a (T u) x (fact u) (on _ u.property)
  have there := invariantPolar_lineDifference F u a (T u) (x+v) (fact u) (on _ u.property)
  rw [diff x u v (sub u.property) (sub hv),dotProduct_add,on _ hv,add_zero,dotProduct_add] at there
  apply mul_left_cancel₀ nx
  linear_combination (here-there)/2

/-- A cubic is affine linear on the translates of an original subspace
of its singular cone. -/
theorem singularSubspace_secondDifference {k : Type} [Field k] [CharZero k] {n : ℕ} {F : Poly k n}
    (hom : F.IsHomogeneous 3) {U : Submodule k (Vec k n)} (sing : (U : Set _)⊆singularCone F)
    (x u v : Vec k n) (hu : u∈U) (hv : v∈U) :
    MvPolynomial.eval ((x+v)+u) F-MvPolynomial.eval (x+v) F=MvPolynomial.eval (x+u) F-MvPolynomial.eval x F := by
  have affine (t : Vec k n) (ht : t∈U) :
      MvPolynomial.eval (x+t) F=MvPolynomial.eval x F+t ⬝ᵥ gradientAt F x := by
    rw [cubic_add_polars hom,(sing ht).1,add_zero,eval_polar_eq_dot_gradient,eval_polar_eq_dot_gradient,
      show gradientAt F t=0 from funext (sing ht).2]
    simp [dot,dotProduct]
  rw [add_assoc,affine (v+u) (U.add_mem hv hu),affine v hv,affine u hu,add_dotProduct]
  ring

/-- Projective counting from two short directions with zero second differences
on an invariant section. Both the subspace and the hyperplane may vary. -/
theorem linearSection_pair_shortFree (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 9≤n)
    (A : ℝ) (one : 1≤A) : ∃ M≥(1:ℝ),withEpsilon K n (fun F B ↦
      (∃ H S : Submodule K (Vec K n),invariantSection F H S ∧
        (∀ x u v,u∈S → v∈S → eval ((x+v)+u) F-eval (x+v) F=eval (x+u) F-eval x F) ∧
        2≤finrank K S ∧ planeHeight S≤A*B^((finrank K S:ℝ)/2)) ∧ shortFree F (M*B)) := by
  let : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  let I := LinearEquiv.refl K (Vec K n)
  obtain ⟨M,oneM,project⟩ := projectiveBoxInCoordinates I
  refine ⟨M,oneM,?_⟩
  let small (F : Poly K n) (B : ℝ) := ∃ H S : Submodule K (Vec K n),invariantSection F H S ∧
    (∀ x u v,u∈S → v∈S → eval ((x+v)+u) F-eval (x+v) F=eval (x+u) F-eval x F) ∧
    2≤finrank K S ∧ planeHeight S≤A*B^((finrank K S:ℝ)/2)
  have sub : withEpsilon K n (fun F B ↦ ¬singularCodim F 1 ∧ coeffHeight F≤B^(19/25:ℝ) ∧ small F B ∧ shortFree F (M*B)) := by
    intro ε ep
    obtain ⟨c,cp,count⟩ := linearSection_pair_zeroBox K n hn A ε one ep
    have mp := zero_lt_one.trans_le oneM
    refine ⟨c*M^((n:ℝ)-2+ε),by positivity,?_⟩
    rintro F geo B two ⟨normal,coeff,⟨H,S,inv,diff,dimS,height⟩,short⟩
    have bp : 0<B := by linarith
    have grow : B≤M*B := le_mul_of_one_le_left bp.le oneM
    have cap := height.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow bp.le grow
      (show 0≤(finrank K S:ℝ)/2 by positivity)) (zero_le_one.trans one))
    have upper : coeffHeight F≤B := coeff.trans ((Real.rpow_le_rpow_of_exponent_le (by linarith : 1≤B)
      (by norm_num : (19/25:ℝ)≤1)).trans_eq (Real.rpow_one _))
    have box := count F H S (M*B) geo normal (two.trans grow) (upper.trans grow) short inv dimS cap diff
    have points := project F geo.1 B (by linarith)
    rw [show linearPullback I.toLinearMap F=F from MvPolynomial.funext fun x ↦ eval_linearPullback _ x F] at points
    refine ⟨atHeight_finite _ _,(Nat.cast_le.mpr points).trans (box.2.trans_eq ?_)⟩
    rw [Real.mul_rpow mp.le bp.le,mul_assoc]
  apply ((strongCoefficientCutoff_proved K n).union ((nonnormalOrPlaneCubicBase_proved K n).union sub)).monoFamily
  rintro F B _ ⟨model,short⟩
  by_cases high : B^(19/25:ℝ)≤coeffHeight F
  · exact Or.inl ⟨by omega,high⟩
  by_cases bad : singularCodim F 1
  · exact Or.inr (Or.inl ⟨by omega,Or.inl bad⟩)
  exact Or.inr (Or.inr ⟨bad,le_of_not_ge high,model,short⟩)

/-- Any subspace of the descended free space whose first two minima
fit in the original width suffices for the rank-zero count. -/
theorem planeConicFive_freeSubspace_shortFree (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 9≤n)
    (A : ℝ) (one : 1≤A) : ∃ M≥(1:ℝ),withEpsilon K n (fun F B ↦
      (∃ E S : Submodule K (Vec K n),rationalPlaneConicFiveFree F E ∧ S≤E ∧
        2≤finrank K S ∧ planeHeight S≤A*B^((finrank K S:ℝ)/2)) ∧ shortFree F (M*B)) := by
  obtain ⟨M,hm,count⟩ := linearSection_pair_shortFree K n hn A one
  refine ⟨M,hm,count.monoFamily ?_⟩
  rintro F B _ ⟨⟨E,S,rat,sub,dim,height⟩,free⟩
  obtain ⟨_,H,inv⟩ := planeConicFive_freeInvariant F E rat
  have invS : invariantSection F H S := ⟨inv.1,sub.trans inv.2.1,fun x hx z hz ↦ inv.2.2 x hx z (sub hz)⟩
  exact ⟨⟨H,S,invS,fun x u v hu hv ↦ conicFree_difference F E rat x u v (sub hu) (sub hv),dim,height⟩,free⟩

/-- The whole marked free space gives the exponent (n-5)/2. -/
theorem planeConicFive_linearFree_shortFree (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 9≤n)
    (A : ℝ) (one : 1≤A) : ∃ M≥(1:ℝ),withEpsilon K n (fun F B ↦
      (∃ E : Submodule K (Vec K n),rationalPlaneConicFiveFree F E ∧
        planeHeight E≤A*B^(((n-5:ℕ):ℝ)/2)) ∧ shortFree F (M*B)) := by
  obtain ⟨M,hm,count⟩ := planeConicFive_freeSubspace_shortFree K n hn A one
  refine ⟨M,hm,count.monoFamily ?_⟩
  rintro F B _ ⟨⟨E,rat,height⟩,free⟩
  have dim := (planeConicFive_freeInvariant F E rat).1
  exact ⟨⟨E,E,rat,le_rfl,by omega,by rwa [show finrank K E=n-5 by omega]⟩,free⟩

end DimensionGrowth
