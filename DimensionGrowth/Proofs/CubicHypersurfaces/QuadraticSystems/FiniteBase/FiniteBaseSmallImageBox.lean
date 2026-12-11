/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.QuaternaryFiniteGeometricPrimeBox
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.QuaternaryFiniteGeometricProjective
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeNormalResidueQuotient
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricSpecialization
import DimensionGrowth.Proofs.ExponentialSums.DeterminantPhases.DeterminantPrimeBox
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLineShortFreeCount
import DimensionGrowth.Proofs.Arithmetic.GoodReduction.ShiftGoodPrimePool
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.ShiftVertexReduction
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.PositiveFlagShiftPrime
import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryAllHeights
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.IndependentSixfolds
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.DimensionGrowthOfShortFreeCubics
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.Hypersurface
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The original short-vertex box with any small-image fifth-scale table
and one certificate for the entire geometric output system at both primes. -/
public noncomputable section
open Module MvPolynomial NumberField Filter
open scoped Classical
namespace DimensionGrowth

/-- The complete original correlation on an effective quaternary normal
model, with constants selected before the fields, coefficients and character. -/
abbrev finiteBaseSmallImageCorrelation (f : ℕ)
    (P : (k : Type) → [Field k] → NormalForms k 4 f → Prop) :=
  let n := f+4
  ∃ (C : ℝ) (d p : ℕ) (T : List (ℝ × ℕ)),0<C ∧ (∀ a∈T,6*a.1-a.2≤5*(n:ℝ)-16) ∧
    ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)],p<ringChar k → ∀ F : Poly k n,
      geoForm 3 F → geomNormal F 4 f (P (Alg k)) → ∀ ψ : AddChar k ℂ,ψ≠1 → ringChar k≠2 →
        rows (fun z : Vec k (n+n) ↦ if front z=0 then 0 else correlationFT ψ (centered F Set.univ) (front z) (back z)) T d C

variable (budget : Claim.arithmeticDisplacementBudget) (difference : Claim.twoPrimeDifference)
    (f : ℕ) (P : (k : Type) → [Field k] → NormalForms k 4 f → Prop)
    (correlation : finiteBaseSmallImageCorrelation f P)
    (essential : ∀ (k : Type) [Field k] [NeZero (2:Alg k)] (M : NormalForms (Alg k) 4 f) (W : Poly (Alg k) (f+4)),
      P (Alg k) M → M.hasModel W → W.IsHomogeneous 3 → effective W=f+4)
include budget difference correlation essential

theorem finiteBaseSmallImage_primeBox (K : Type) [Field K] [NumberField K] (n : ℕ) (ten : 10≤n) (fit : f+4≤n) :
    ∃ (p : ℕ) (c : ℝ),0<c ∧ ∃ R≥(1:ℝ), ∃ T : ℝ,∀ B≥T, ∀ I J : Ideal (𝓞 K),
      I∈primeDyad K (B^(4/5:ℝ)) → ∀ (big : J∈primeDyad K (B^(6/5:ℝ))),I≠J →
      letI : J.IsMaximal := big.2.1.isMaximal big.1
      letI := Ideal.Quotient.field J
      ∀ F : Poly (𝓞 K) n,F.IsHomogeneous 3 → map (Ideal.Quotient.mk I) F≠0 → p<ringChar (𝓞 K ⧸ J) →
        let G := map (Ideal.Quotient.mk J) F
        geoForm 3 G → geomNormal G 4 f (P (Alg _)) →
        (∀ h∈shiftPool (K:=K) n I (R*B),(Ideal.Quotient.mk J) ∘ h∈vertex G → h=0) →
        CardBound (zeroBox (map (algebraMap (𝓞 K) K) F) B) (c*B^((n:ℝ)-2)) := by
  let s := f+4
  obtain ⟨C,d,p,T,cp,cost,estimate⟩ := correlation
  let U := quotientFrequencyTable (n-s) T
  obtain ⟨b,lift⟩ := centeredCorrelation_quotientRows s n d
  obtain ⟨c,pos,R,ro,B₀,box⟩ := scaledMaskedTable_goodPrimeBox_of_vertex budget difference K n n b (by omega) C U (1/5) (by norm_num) (by norm_num)
    (quotientFrequency_fifthExponent fit T cost)
  refine ⟨max 3 p,c,pos,R,ro,B₀,?_⟩
  intro B large I J small big apart
  let : J.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field J
  let _ := Ring.HasFiniteQuotients.finiteQuotient big.1
  let k := 𝓞 K ⧸ J
  let _ := Fintype.ofFinite k
  intro F hom nz high G geo geom vertices
  have char : 3<ringChar k := (le_max_left ..).trans_lt high
  let : NeZero (2:k) := ⟨Ring.two_ne_zero (by omega)⟩
  let : NeZero (3:k) := ⟨fun h ↦ by
    have := Nat.le_of_dvd (by decide : 0<3) ((ringChar.spec k 3).mp (by simpa using h))
    omega⟩
  let : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap k (Alg k))).mpr (NeZero.ne (2:k))⟩
  obtain ⟨rank,W,L,onto,eq,geoW,modelW⟩ :=
    normalForms_residueQuotient _ (fun M W h pres deg ↦ essential k M W h pres deg) char geo geom
  have empty : complexity (∅ : Set (Vec (Alg k) n)) n := ⟨le_rfl,[],by simp,by simp,by ext; simp⟩
  apply box B large I J (by simpa only [show (1-(1:ℝ)/5)=4/5 by norm_num] using small)
    (by simpa only [show (1+(1:ℝ)/5)=6/5 by norm_num] using big) apart F hom nz n (by linarith [show (10:ℝ)≤n by exact_mod_cast ten]) (Or.inr ⟨rfl,vertices⟩) ∅ empty (Or.inl rfl)
  intro _ ψ nt
  let V (z : Vec k (n+n)) := if L (front z)=0 then 0 else correlationFT ψ (centered G Set.univ) (front z) (back z)
  have row : rows V U b C := by
    change rows (fun z : Vec k (n+n) ↦ if L (front z)=0 then 0 else correlationFT ψ (centered G Set.univ) (front z) (back z)) U b C
    rw [eq]
    exact lift k L onto W ψ nt C T cp.le (estimate k ((le_max_right ..).trans_lt high) W geoW modelW ψ nt (by omega))
  refine ⟨V,row,?_⟩
  intro h outside l
  have away : L h≠0 := by
    intro zero
    apply outside
    change polar G h=0
    rw [eq,polar_linearPullback,zero,show polar W 0=0 by simp [polar],map_zero]
  have mask : {y : Vec k n | ¬geomGrid (∅ : Set _) y}=Set.univ := by ext; simp [geomGrid]
  rw [mask,←centeredCorrelation_scalarSplit ψ nt]
  change _≤‖if L (front (Fin.append h l))=0 then 0 else
    correlationFT ψ (centered G Set.univ) (front (Fin.append h l)) (back (Fin.append h l))‖
  rw [show front (Fin.append h l)=h from funext (Fin.append_left h l),
    show back (Fin.append h l)=l from funext (Fin.append_right h l),ite_eq_right away]


theorem finiteBaseSmallImage_integralBox_of_system (good : Claim.goodReduction) (tests : NormalSystemTests 4 f P)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (ten : 10≤n) (fit : f+4≤n) (A D : ℝ) (oneA : 1≤A) (oneD : 1≤D) :
    ∃ c > (0:ℝ), ∃ R ≥ (1:ℝ), ∃ B₀,∀ B≥B₀,∀ F : Poly (𝓞 K) n,F.IsHomogeneous 3 →
      (∀ i,integralWidth (F.coeff i:K) (B^A)) → let G := map (algebraMap (𝓞 K) K) F
      geoForm 3 G → geomNormal G 4 f (P (Alg K)) → largeCoefficients G (D*B^(19/25:ℝ)) → shortFree G (R*B) →
      CardBound (zeroBox G B) (c*B^((n:ℝ)-2)) := by
  obtain ⟨p,c,cp,R,ro,B₁,box⟩ := finiteBaseSmallImage_primeBox budget difference f P correlation essential K n ten fit
  obtain ⟨B₂,nonvertex⟩ := scaledShiftPool_nonvertex K n D R oneD ro
  obtain ⟨d,cert⟩ := normalPresentation_systemCertificate K n 4 f P tests
  let H := max 1 (A*d)
  obtain ⟨_,B₃,choose⟩ := good.2 K 0 H (4/5) (le_max_left ..) (by norm_num)
  obtain ⟨B₄,threshold⟩ := eventually_atTop.mp <|
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<2/5)).eventually_gt_atTop (2:ℝ)).and
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<6/5)).eventually_gt_atTop ((p:ℝ)^finrank ℚ K))
  refine ⟨c,cp,R,ro,max (max 2 B₁) (max B₂ (max B₃ B₄)),?_⟩
  rintro B high F hom width G geo ⟨M,model,member⟩ coeff free
  obtain ⟨early,late⟩ := max_le_iff.mp high
  obtain ⟨two,t₁⟩ := max_le_iff.mp early
  obtain ⟨t₂,later⟩ := max_le_iff.mp late
  obtain ⟨t₃,t₄⟩ := max_le_iff.mp later
  have one : 1≤B := by linarith
  have bp := zero_lt_one.trans_le one
  obtain ⟨sep,large⟩ := threshold B t₄
  have wide : 2≤B^A := two.trans (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le one oneA)
  obtain ⟨z,nz,sz,keep⟩ := cert F (B^A) wide hom width geo M model
  let S : Finset (𝓞 K) := {z}
  have card : (S.card:ℝ)≤H := by simpa only [S,Finset.card_singleton,Nat.cast_one] using le_max_left 1 (A*d)
  have size (u) (h : u∈S) : u≠0 ∧ |(Algebra.norm ℚ (u:K):ℚ)|≤B^H := by
    obtain rfl : u=z := Finset.mem_singleton.mp h
    rw [absNorm_span_eq_abs_fieldNorm,←Real.rpow_mul_natCast bp.le] at sz
    exact ⟨nz,sz.trans (Real.rpow_le_rpow_of_exponent_le one (le_max_right ..))⟩
  obtain ⟨P,small,_,avoidP⟩ := (choose B t₃).2 S (B^(4/5:ℝ)) card le_rfl size
  obtain ⟨J,big,_,avoidJ⟩ := (choose B t₃).2 S (B^(6/5:ℝ)) card (Real.rpow_le_rpow_of_exponent_le one (by norm_num)) size
  have apart : P≠J := by
    rintro rfl
    apply (not_lt_of_ge (big.2.2.1.trans small.2.2.2))
    calc 2*B^(4/5:ℝ)<B^(2/5:ℝ)*B^(4/5:ℝ) := mul_lt_mul_of_pos_right sep (Real.rpow_pos_of_pos bp _)
         _=B^(6/5:ℝ) := by rw [←Real.rpow_add bp];norm_num
  let : P.IsMaximal := small.2.1.isMaximal small.1
  let : J.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field P
  let _ := Ideal.Quotient.field J
  have kp := keep (𝓞 K ⧸ P) (Ideal.Quotient.mk P)
    (fun h ↦ avoidP z (Finset.mem_singleton_self _) (Ideal.Quotient.eq_zero_iff_mem.mp h))
  obtain ⟨geoj,_,N,present,_,preserve⟩ := keep (𝓞 K ⧸ J) (Ideal.Quotient.mk J)
    (fun h ↦ avoidJ z (Finset.mem_singleton_self _) (Ideal.Quotient.eq_zero_iff_mem.mp h))
  apply box B t₁ P J small big apart F hom kp.1.irreducible.ne_zero
    (shiftPrime_largeCharacteristic K large big (Ideal.Quotient.mk J) Ideal.mk_ker) geoj ⟨N,present,preserve member⟩
  intro h shift closed
  by_contra nonzero
  have survives := nonvertex B t₂ F (hom.map _) coeff free P small J big apart.symm h shift nonzero
  rw [shiftIntegralPolar_map] at survives
  exact survives (by simpa only [vertex,Set.mem_ofPred_eq,polar,shiftIntegralPolar,smul_eq_C_mul] using closed)


theorem finiteBaseSmallImage_shortFree_of_system (good : Claim.goodReduction) (tests : NormalSystemTests 4 f P)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (ten : 10≤n) (fit : f+4≤n) :
    ∃ R ≥ (1:ℝ), sharp K n (fun F B ↦ geomNormal F 4 f (P (Alg K)) ∧
      coeffHeight F≤B^(19/25:ℝ) ∧ shortFree F (R*B)) := by
  apply shortFreeSharp_of_integralBoxes K n ten _ (fun geo nz shape ↦ geomNormal_cubic_scale geo.1 nz shape)
  intro A one
  exact finiteBaseSmallImage_integralBox_of_system budget difference f P correlation essential good tests K n ten fit 2 A (by norm_num) one

/-- Short original vertices are removed while keeping the same geometric
presentation on the effective quotient. This counts every height and
vertex once the fixed four- or five-output row table has been established. -/
theorem finiteBaseSmallImage_allHeights_of_system (good : Claim.goodReduction) (cut : Claim.strongCoefficientCutoff)
    (seven : Claim.cubicSevenfolds) (tests : NormalSystemTests 4 f P) (lo : 4≤f) (hi : f≤5)
    (K : Type) [Field K] [NumberField K] (n : ℕ) :
    withEpsilon K n (fun F _ ↦ effective F=f+4 ∧ geomNormal F 4 f (P (Alg K))) := by
  let s := f+4
  let family (G : Poly K s) := effective G=s ∧ geomNormal G 4 f (P (Alg K))
  by_cases below : n<s
  · intro ε _
    refine ⟨1,one_pos,?_⟩
    rintro F _ B _ ⟨rank,_⟩
    have cap := effective_le_variables F
    dsimp [s] at below
    omega
  by_cases eight : n=8
  · subst n
    have all : withEpsilon K 8 (fun _ _ ↦ True) := fun ε ep ↦ cubicEstimate_of_variety (cubicSixfolds_proved K 7 ε ep)
    exact all.monoFamily fun _ _ _ _ ↦ trivial
  let b := 9-s
  have nine : s+b=9 := by dsimp [s,b];omega
  have start : withEpsilon K (s+b) (fun F _ ↦ ∃ G : Poly K s,family G ∧ presents F (fun x ↦ eval x G)) := by
    rw [nine]
    have all : withEpsilon K 9 (fun _ _ ↦ True) := fun ε ep ↦ cubicEstimate_of_variety (seven K 8 ε ep)
    exact all.monoFamily fun _ _ _ _ ↦ trivial
  obtain ⟨j,rfl⟩ : ∃ j,n=s+j := ⟨n-s,by omega⟩
  have large : b≤j := by dsimp [b,s] at *;omega
  apply ((fixedFamilyInduction K s b family (by dsimp [s];omega) start ?_ j large)).monoFamily
    (fun F _ _ h ↦ (geomNormal_effectivePresentation (P (Alg K)) F).mp h)
  intro a enough
  let m := s+a+1
  have ten : 10 ≤ m := by dsimp [m];omega
  obtain ⟨R,ro,count⟩ := finiteBaseSmallImage_shortFree_of_system budget difference f P correlation essential good tests K m ten (by dsimp [m,s];omega)
  refine ⟨R,zero_lt_one.trans_le ro,((cut K m).union count.withEpsilon).monoFamily ?_⟩
  rintro F B _ ⟨shape,free⟩
  by_cases high : B^(19/25:ℝ)≤coeffHeight F
  · exact Or.inl ⟨by omega,high⟩
  exact Or.inr ⟨((geomNormal_effectivePresentation (P (Alg K)) F).mpr shape).2,(le_of_not_ge high),free⟩

theorem finiteBaseSmallImage_integralBox (good : Claim.goodReduction) (tests : NormalOutputTests 4 f P)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (ten : 10≤n) (fit : f+4≤n) (A D : ℝ) (oneA : 1≤A) (oneD : 1≤D) :
    ∃ c > (0:ℝ), ∃ R ≥ (1:ℝ), ∃ B₀,∀ B≥B₀,∀ F : Poly (𝓞 K) n,F.IsHomogeneous 3 →
      (∀ i,integralWidth (F.coeff i:K) (B^A)) → let G := map (algebraMap (𝓞 K) K) F
      geoForm 3 G → geomNormal G 4 f (P (Alg K)) → largeCoefficients G (D*B^(19/25:ℝ)) → shortFree G (R*B) →
      CardBound (zeroBox G B) (c*B^((n:ℝ)-2)) :=
  finiteBaseSmallImage_integralBox_of_system budget difference f P correlation essential good (normalSystemTests_of_output tests) K n ten fit A D oneA oneD

theorem finiteBaseSmallImage_shortFree (good : Claim.goodReduction) (tests : NormalOutputTests 4 f P)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (ten : 10≤n) (fit : f+4≤n) :
    ∃ R ≥ (1:ℝ), sharp K n (fun F B ↦ geomNormal F 4 f (P (Alg K)) ∧
      coeffHeight F≤B^(19/25:ℝ) ∧ shortFree F (R*B)) :=
  finiteBaseSmallImage_shortFree_of_system budget difference f P correlation essential good (normalSystemTests_of_output tests) K n ten fit

theorem finiteBaseSmallImage_allHeights (good : Claim.goodReduction) (cut : Claim.strongCoefficientCutoff)
    (seven : Claim.cubicSevenfolds) (tests : NormalOutputTests 4 f P) (lo : 4≤f) (hi : f≤5)
    (K : Type) [Field K] [NumberField K] (n : ℕ) :
    withEpsilon K n (fun F _ ↦ effective F=f+4 ∧ geomNormal F 4 f (P (Alg K))) :=
  finiteBaseSmallImage_allHeights_of_system budget difference f P correlation essential good cut seven (normalSystemTests_of_output tests) lo hi K n

end DimensionGrowth
