/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.RankStrata.RankTwoDisplacementCount
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarShiftLattice
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.MinimumFrameCoordinates
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicHessianMap
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularOrConicalSections

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.RankStrata.RankTwoPassingShifts
public import DimensionGrowth.Sharp.StrictDirections
public import DimensionGrowth.Sharp.ExceptionalShift
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.RankStrata.RankTwoDisplacementCount
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.RankStrata.RankTwoFlagBox
import Mathlib.Tactic

/-! Exact endpoint. Adapted from RankTwoPassingShifts. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth.SharpShift

theorem flagEstimate (lattice : Claim.latticeMinima)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 10≤n) (A M : ℝ)
    (ao : 1≤A) (mo : 1≤M) :
    ∃ C > (0:ℝ), ∀ (F : Poly K n) (B : ℝ) (H E : Submodule K (Vec K n)),
      geoForm 3 F → ¬singularCodim F 1 → 2≤B → coeffHeight F≤A*B^A →
      invariantSection F H E → shortFree F B → let L := B^(1/5:ℝ)
      CardBound ((E:Set _) ∩ integralBox K n (M*L)) (C*L^2) ∨
        CardBound (zeroBox F B) (C*B^((n:ℝ)-2)) := by
  let P := max A ((2*M)^2)
  have po : 1≤P := ao.trans (le_max_left ..)
  obtain ⟨D,dp,direct⟩ := Result.cubicTwoDirections K n P 1 po one_pos (by omega)
  obtain ⟨c,co,pack⟩ := shortSubspaceBox_count lattice K n
  let C := max (c*M^2) D
  refine ⟨C,dp.trans_le (le_max_right ..),?_⟩
  intro F B H E geo normal two coeff inv short L
  have bo : 1≤B := by linarith
  have bp := zero_lt_one.trans_le bo
  have lo : 1≤L := Real.one_le_rpow bo (by norm_num)
  have width_one := one_le_mul_of_one_le_of_one_le mo lo
  let U := integralBoxSpan E (M*L)
  by_cases small : finrank K U ≤ 2
  · left
    apply (pack E _ width_one).weaken
    calc
      _ ≤ c*(M*L)^(finrank K U) := div_le_self (by positivity) (Height.one_le_mulHeight _)
      _ ≤ c*(M*L)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ width_one small) (zero_le_one.trans co)
      _ = (c*M^2)*L^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left ..) (sq_nonneg _)
  right
  have rank : 3≤finrank K E := (by omega : 3≤finrank K U).trans (Submodule.finrank_mono (integralBoxSpan_le E _))
  obtain ⟨V,leV,dim,_,minV⟩ := firstTwoMinimaPlane E (by omega)
  have qbound := relMinimum_le_of_rank E (zero_le_one.trans width_one) (by change 2≤finrank K U; omega)
  let q := relMinimum V 2
  have qle : q≤(2*M)*L := (minV.trans (mul_le_mul_of_nonneg_left qbound (by norm_num))).trans_eq (mul_assoc ..).symm
  have Mp : 1≤2*M := by linarith
  have Mp' : 2*M≤P := (le_self_pow₀ Mp (by decide : (2:ℕ)≠0)).trans (le_max_right ..)
  have wide : coeffHeight F≤P*B^P := coeff.trans (mul_le_mul (le_max_left ..) (Real.rpow_le_rpow_of_exponent_le bo (le_max_left A _))
    (Real.rpow_nonneg bp.le _) (zero_le_one.trans po))
  have count := direct F H E B geo normal two wide inv short
    (Or.inr ⟨V,leV,dim,qle.trans (mul_le_mul_of_nonneg_right Mp' (zero_le_one.trans lo))⟩)
  exact count.weaken (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg bp.le _))

theorem rankTwoScaled (lattice : Claim.latticeMinima)
    (boxes : Claim.boxesAndGrid) (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 10≤n)
    (A M : ℝ) (ao : 1≤A) (mo : 1≤M) :
    ∃ C > (0:ℝ), ∀ (F : Poly K n) (B : ℝ), geoForm 3 F → singularCodim F 4 →
      2≤B → shortFree F B → coeffHeight F≤A*B^A → let L := B^(1/5:ℝ)
      CardBound {h ∈ integralBox K n (M*L) | eval h F=0 ∧ (hessian F h).rank≤2} (C*L^(n-5)) ∨
        CardBound (zeroBox F B) (C*B^((n:ℝ)-2)) := by
  obtain ⟨d,planes⟩ := rankTwo_rationalTangentFlags n (by omega)
  obtain ⟨V,vp,flag⟩ := flagEstimate lattice K n hn A M ao mo
  obtain ⟨S,sp,singular⟩ := codimFour_singularBox boxes K n
  let C := max V (S*M^(n-5)+d*V)
  refine ⟨C,vp.trans_le (le_max_left ..),?_⟩
  intro F B geo cod two short coeff L
  have bo : 1≤B := by linarith
  have bp := zero_lt_one.trans_le bo
  have lo : 1≤L := Real.one_le_rpow bo (by norm_num)
  have normal : ¬singularCodim F 1 := by
    rintro ⟨i,di,ni⟩
    obtain ⟨j,dj,nj⟩ := cod
    have eq : i=j := by exact_mod_cast di.symm.trans dj
    omega
  by_cases counted : CardBound (zeroBox F B) (V*B^((n:ℝ)-2))
  · exact Or.inr (counted.weaken (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.rpow_nonneg bp.le _)))
  left
  obtain ⟨T,size,dim,cover⟩ := planes K F geo
  let piece (H : T) := ((sectionVertexSpace F H.val : Submodule K _) : Set _) ∩ integralBox K n (M*L)
  let smooth := {x∈integralBox K n (M*L) | eval x F=0 ∧ gradientAt F x≠0 ∧ (hessian F x).rank≤2}
  have each (H : T) : CardBound (piece H) (V*L^2) :=
    (flag F B H.val (sectionVertexSpace F H.val) geo normal two coeff
      (sectionVertex_invariant F H.val (dim _ H.property)) short).resolve_right counted
  have occupied := cardBound_of_finite_cover smooth piece (by
    rintro x ⟨box,onF,regular,rank⟩
    obtain ⟨H,ht,member⟩ := cover x onF regular rank
    exact ⟨⟨H,ht⟩,member,box⟩) each
  have smoothBound : CardBound smooth ((d*V)*L^(n-5)) := by
    apply occupied.weaken
    rw [Fintype.card_coe,←mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr size) vp.le)
      (pow_le_pow_right₀ lo (by omega : 2≤n-5)) (sq_nonneg _) (mul_nonneg (Nat.cast_nonneg _) vp.le)
  have sing := singular F (M*L) geo.1 cod (one_le_mul_of_one_le_of_one_le mo lo)
  rw [mul_pow,←mul_assoc] at sing
  have all := sing.union smoothBound
  rw [←add_mul] at all
  apply (all.weaken (mul_le_mul_of_nonneg_right (le_max_right ..) (pow_nonneg (zero_le_one.trans lo) _))).subset
  rintro h ⟨box,onF,rank⟩
  by_cases reg : gradientAt F h≠0
  · exact Or.inr ⟨box,onF,reg,rank⟩
  exact Or.inl ⟨box,onF,fun i ↦ congrFun (not_ne_iff.mp reg) i⟩

theorem rankTwoPassed (lattice : Claim.latticeMinima)
    (boxes : Claim.boxesAndGrid) (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 10≤n)
    (A : ℝ) (ao : 1≤A) :
    ∃ C > (0:ℝ), ∀ (F : Poly (𝓞 K) n) (B : ℝ), let f := map (algebraMap (𝓞 K) K) F
      geoForm 3 f → singularCodim f 4 → 2≤B → shortFree f (A*B) → largeCoefficients f (A*B^(19/25:ℝ)) →
      CardBound (zeroBox f B) (C*B^((n:ℝ)-2)) ∨
      ∀ I ∈ primeDyad K (B^(4/5:ℝ)), ∀ (J : Ideal (𝓞 K)),
        ∀ (k : Type) [Field k] [IsAlgClosed k] (ρ : 𝓞 K →+* k), RingHom.ker ρ=J →
        CardBound {h ∈ shiftPool (K:=K) n I B | preservesPolarShift K F h J ∧
          eval (ρ ∘ h) (map ρ F)=0 ∧ (hessian (map ρ F) (ρ ∘ h)).rank≤2} (C*(B^(1/5:ℝ))^(n-5)) := by
  obtain ⟨M,mo,transfer⟩ := shiftPool_coneTransfer K
  obtain ⟨C,cp,count⟩ := rankTwoScaled lattice boxes K n hn A M ao mo
  refine ⟨C,cp,?_⟩
  intro F B f geo cod two free coeff
  have bo : 1≤B := by linarith
  have bp := zero_lt_one.trans_le bo
  have width := height_of_integralWidth (fun i : f.support ↦ f.coeff i.val)
    (one_le_mul_of_one_le_of_one_le ao (Real.one_le_rpow bo (by norm_num : (0:ℝ)≤19/25))) (fun i ↦ coeff i.val i.property)
  have wide : coeffHeight f ≤ A*B^A := width.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le bo (by linarith : (19/25:ℝ)≤A)) (zero_le_one.trans ao))
  have short : shortFree f B := fun x hx ↦ free x ⟨hx.1,hx.2.1,
    fun i v ↦ (hx.2.2 i v).trans (le_mul_of_one_le_left bp.le ao)⟩
  rcases count f B geo cod two short wide with bounded | direct
  · right
    intro I small J k _ _ ρ ker
    let R := {u : Vec K n | eval u f=0 ∧ (hessian f u).rank≤2}
    have cone (s : K) (ns : s≠0) (x : Vec K n) (hx : x∈R) : s • x∈R := by
      refine ⟨by rw [geo.1.eval_smul,hx.1,mul_zero],?_⟩
      rw [←cubicHessianMap_apply geo.1,map_smul,rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero ns),
        cubicHessianMap_apply geo.1]
      exact hx.2
    apply (transfer n B bo I small R _ cone bounded).subset
    rintro h ⟨pool,kept,van,low⟩
    exact ⟨pool,(preservesPolarShift_rankTwo kept ρ ker).mp ⟨van,low⟩⟩
  · exact Or.inl direct


theorem trueShifts
    (K : Type) [Field K] [NumberField K] (n b : ℕ)
    (hn : 10≤n) (ambient : n=b+6) (prev : sharpHypersurfaceAt K (n-3) 3) :
    ∃ C : ℝ, ∀ (f : Poly K n) (B : ℝ),
      geoForm 3 f → singularCodim f 4 → n-effective f<b → 1≤B →
      ∀ I ∈ primeDyad K (B^(4/5:ℝ)), CardBound {h ∈ shiftPool (K:=K) n I B |
        geomGrid (exceptionalT (geometric f) b) (fun i ↦ (h i:K))} (C*(B^(1/5:ℝ))^((n:ℝ)-3)) := by
  obtain ⟨c,co,transfer⟩ := shiftPool_coneTransfer K
  obtain ⟨D,_,bound⟩ := Result.cubicExceptionalShift K n b hn ambient prev
  let e := (n:ℝ)-3
  refine ⟨D*c^e,?_⟩
  intro f B geo cod vertex bo I small
  let L := B^(1/5:ℝ)
  let S := {x : Vec K n | geomGrid (exceptionalT (geometric f) b) x}
  have lp : 1≤L := Real.one_le_rpow bo (by norm_num)
  have cone (s : K) (nz : s≠0) (x : Vec K n) (hx : x∈S) : s • x ∈ S := by
    let φ := algebraMap K (Alg K)
    change extendVec φ (s • x) ∈ exceptionalT (geometric f) b
    have eq : extendVec φ (s • x)=φ s • extendVec φ x := by ext i; exact map_mul ..
    rw [eq]
    exact (exceptionalT_smul_iff (F:=geometric f) (geo.1.map φ) ((map_ne_zero φ).mpr nz) _ b).mpr hx
  have large := bound f (c*L) geo cod vertex (one_le_mul_of_one_le_of_one_le co lp)
  have total := transfer n B bo I small S _ cone large
  change CardBound _ (D*(c*L)^e) at total
  rwa [Real.mul_rpow (zero_le_one.trans co) (zero_le_one.trans lp),←mul_assoc] at total

/-- The same estimate counts the residue midpoint of every passing
shift, for every chosen prime. -/
theorem passingShifts
    (K : Type) [Field K] [NumberField K] (n b : ℕ)
    (hn : 10≤n) (ambient : n=b+6) (prev : sharpHypersurfaceAt K (n-3) 3) :
    ∃ C : ℝ, ∀ (F : Poly (𝓞 K) n) (B : ℝ), let f := map (algebraMap (𝓞 K) K) F
      geoForm 3 f → singularCodim f 4 → n-effective f<b → 1≤B →
      ∀ I ∈ primeDyad K (B^(4/5:ℝ)), ∀ (J : Ideal (𝓞 K)),
        ∀ (k : Type) [Field k] [IsAlgClosed k] (ρ : 𝓞 K →+* k), RingHom.ker ρ=J →
        CardBound {h ∈ shiftPool (K:=K) n I B | preservesPolarShift K F h J ∧
          ρ ∘ h ∈ exceptionalT (map ρ F) b} (C*(B^(1/5:ℝ))^((n:ℝ)-3)) := by
  obtain ⟨C,bound⟩ := trueShifts K n b hn ambient prev
  refine ⟨C,?_⟩
  intro F B f geo cod vertex bo I small J k _ _ ρ ker
  apply (bound f B geo cod vertex bo I small).subset
  rintro h ⟨pool,kept,bad⟩
  refine ⟨pool,?_⟩
  have orig := (preservesPolarShift_exceptionalT kept ρ ker b).mp bad
  change ((algebraMap K (Alg K)).comp (algebraMap (𝓞 K) K)) ∘ h ∈
    exceptionalT (map (algebraMap K (Alg K)) (map (algebraMap (𝓞 K) K) F)) b
  rwa [MvPolynomial.map_map]

end DimensionGrowth.SharpShift
