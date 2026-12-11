/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalPrimeBox
public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalCountReduction
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargeRegularRadicalHeights
import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularPencils.RegularPencilScaledModel
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLineShortFreeCount
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeSixProjective
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicGeometrySpecialization
import DimensionGrowth.Proofs.Arithmetic.Heights.CoefficientHeights.IndependentStrongCutoff
import DimensionGrowth.Proofs.Arithmetic.PrimeIdeals.NumberFieldPrimeEstimates
import DimensionGrowth.Proofs.Arithmetic.GoodReduction.ShiftGoodPrimePool

/-! Original projective height in the count for pencils with moving radicals. A bounded residue certificate
need only supply the split ground-field pencil, its endpoint geometry and
the two off-vertex scalar pieces. The geometric integrity, effective
dimension, prime selection, coefficient cutoff and vertex lift are separate
proved inputs. -/
public noncomputable section
open Module MvPolynomial NumberField Filter
open scoped Classical Topology
namespace DimensionGrowth.MovingRadical

/-- The remaining local data at good reductions of the original pencil.
The geometric presentation permits an arbitrary original vertex.
The maximum rank and common radical dimension are chosen before the good prime. -/
@[expose] def residueCertificate (K : Type) [Field K] [NumberField K] (n N : ℕ) : Prop :=
  ∃ b C p d : ℕ, ∀ (F : Poly (𝓞 K) n) (T : ℝ), 2≤T → F.IsHomogeneous 3 →
    (∀ i,integralWidth (F.coeff i:K) T) → let g := map (algebraMap (𝓞 K) K) F
    geoForm 3 g → pencilCase g N (fun P ↦ ¬P.regularModRadical) →
    ∃ (r f : ℕ) (z : 𝓞 K), r+f<N ∧ (f=0 → N+8≤3*r) ∧ (0<f → N+2≤3*r) ∧ z≠0 ∧ ((Ideal.span {z}).absNorm:ℝ)≤T^d ∧
      ∀ (k : Type) [Field k] [Fintype k] (ρ : 𝓞 K →+* k), p<ringChar k → ρ z≠0 →
        originalRows N r f b C (map ρ F)

/-- Select both primes with one norm-bounded certificate and sum the
constants for the finitely many possible ranks of the regular quotient. -/
theorem integralBox (K : Type) [Field K] [NumberField K] (n N : ℕ) (ten : 10≤n)
    (seven : 7≤N) (fit : N+2≤n) (cert : residueCertificate K n N)
    (A D : ℝ) (oneA : 1≤A) (oneD : 1≤D) :
    ∃ c > (0:ℝ), ∃ B₀, ∀ B≥B₀, ∀ F : Poly (𝓞 K) n, F.IsHomogeneous 3 →
      (∀ i, integralWidth (F.coeff i:K) (B^A)) → let g := map (algebraMap (𝓞 K) K) F
      geoForm 3 g → pencilCase g N (fun P ↦ ¬P.regularModRadical) →
      (N=7 → largeCoefficients g (D*B^(19/25:ℝ)) ∧ shortFree g (D*B)) →
      CardBound (zeroBox g B) (c*B^((n:ℝ)-2)) := by
  obtain ⟨b,C,p,d,localData⟩ := cert
  let ranks := ((Finset.range N).product (Finset.range N)).filter fun j ↦
    j.1+j.2<N ∧ (j.2=0 → N+8≤3*j.1) ∧ (0<j.2 → N+2≤3*j.1)
  have atRank (i : ranks) := primeBox K n N i.val.1 i.val.2 b C ten seven
    (Finset.mem_filter.mp i.property).2.1 (Finset.mem_filter.mp i.property).2.2.1
    (Finset.mem_filter.mp i.property).2.2.2 fit D oneD
  choose c cp T atPrime using atRank
  let U := ∑ i : ranks, |T i|
  let V := ∑ i : ranks, c i
  have Tv (i : ranks) : T i ≤ U := (le_abs_self _).trans
    (Finset.single_le_sum (fun j _ ↦ abs_nonneg (T j)) (Finset.mem_univ i))
  have Cv (i : ranks) : c i ≤ V := Finset.single_le_sum (fun j _ ↦ (cp j).le) (Finset.mem_univ i)
  have vp : 0≤V := Finset.sum_nonneg fun i _ ↦ (cp i).le
  obtain ⟨e,geom⟩ := cubicGeometry_reductionCertificate K n
  obtain ⟨r,irr⟩ := otherPrime_reductionCertificate K n 3 (by decide)
  let H := max 1 (A*((d+e+r:ℕ):ℝ))
  obtain ⟨T₁,choose⟩ := exists_good_prime K numberFieldPrimeEstimates H (4/5) (le_max_left ..) (by norm_num)
  let p₀ := max 2 p
  obtain ⟨T₂,threshold⟩ := eventually_atTop.mp <|
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<2/5)).eventually_gt_atTop (2:ℝ)).and
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<6/5)).eventually_gt_atTop ((p₀:ℝ)^finrank ℚ K))
  refine ⟨V+1,by linarith,max (max 2 U) (max T₁ T₂),?_⟩
  rintro B high F hom width g geo branch short
  obtain ⟨⟨two,t₀⟩,t₁,t₂⟩ := (max_le_iff.trans (and_congr max_le_iff max_le_iff)).mp high
  have one : 1≤B := by linarith
  have bp := zero_lt_one.trans_le one
  have wide : 2≤B^A := two.trans (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le one oneA)
  obtain ⟨sep,large⟩ := threshold B t₂
  obtain ⟨rk,f,a,moving,empty,active,na,sa,shape⟩ := localData F (B^A) wide hom width geo branch
  obtain ⟨v,nv,sv,rank⟩ := geom F (B^A) wide hom.totalDegree_le (fun i _ ↦ width i)
  have ng : g ≠ 0 := fun van ↦ geo.2.ne_zero (by rw [van]; exact map_zero _)
  have degree := hom.totalDegree (fun van ↦ ng (by simp [g,van]))
  obtain ⟨u,nu,su,reduced⟩ := (irr (B^A) F wide degree geo.2
    (fun i _ ↦ by simpa only [g,coeff_map] using width i)).1
  let z := a*v*u
  let S : Finset (𝓞 K) := {z}
  have card : (S.card:ℝ)≤H := by simpa only [S,Finset.card_singleton,Nat.cast_one] using le_max_left 1 (A*((d+e+r:ℕ):ℝ))
  have size (x) (hx : x∈S) : x≠0 ∧ |(Algebra.norm ℚ (x:K):ℚ)|≤B^H := by
    obtain rfl : x=z := Finset.mem_singleton.mp hx
    refine ⟨mul_ne_zero (mul_ne_zero na nv) nu,?_⟩
    have bound : ((Ideal.span {z}).absNorm:ℝ)≤(B^A)^(d+e+r) := by
      simp only [z,←Ideal.span_singleton_mul_span_singleton,map_mul,Nat.cast_mul,pow_add]
      gcongr
    rw [absNorm_span_eq_abs_fieldNorm,←Real.rpow_mul_natCast bp.le] at bound
    exact bound.trans (Real.rpow_le_rpow_of_exponent_le one (le_max_right ..))
  obtain ⟨I,small,_,avoidI⟩ := choose B t₁ S (B^(4/5:ℝ)) card le_rfl size
  obtain ⟨J,big,_,avoidJ⟩ := choose B t₁ S (B^(6/5:ℝ)) card (Real.rpow_le_rpow_of_exponent_le one (by norm_num)) size
  have apart : I≠J := by
    rintro rfl
    apply (not_lt_of_ge (big.2.2.1.trans small.2.2.2))
    calc 2*B^(4/5:ℝ) < B^(2/5:ℝ)*B^(4/5:ℝ) := mul_lt_mul_of_pos_right sep (Real.rpow_pos_of_pos bp _)
         _ = B^(6/5:ℝ) := by rw [←Real.rpow_add bp]; norm_num
  let : I.IsMaximal := small.2.1.isMaximal small.1
  let : J.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field I
  let _ := Ideal.Quotient.field J
  let _ := Ring.HasFiniteQuotients.finiteQuotient big.1
  let _ := Fintype.ofFinite (𝓞 K ⧸ J)
  have goodI : Ideal.Quotient.mk I z≠0 := fun h ↦ avoidI z (Finset.mem_singleton_self _) (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have goodJ : Ideal.Quotient.mk J z≠0 := fun h ↦ avoidJ z (Finset.mem_singleton_self _) (Ideal.Quotient.eq_zero_iff_mem.mp h)
  simp only [z,map_mul,mul_ne_zero_iff] at goodI goodJ
  have geoI : geoForm 3 (map (Ideal.Quotient.mk I) F) := ⟨hom.map _,(reduced _ _ goodI.2).2⟩
  have geoJ : geoForm 3 (map (Ideal.Quotient.mk J) F) := ⟨hom.map _,(reduced _ _ goodJ.2).2⟩
  have char := shiftPrime_largeCharacteristic K large big (Ideal.Quotient.mk J) Ideal.mk_ker
  have data := shape _ (Ideal.Quotient.mk J) ((le_max_right ..).trans_lt char) goodJ.1.1
  let i : ranks := ⟨(rk,f),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr (by omega)⟩,moving,empty,active⟩⟩
  have localBox := atPrime i B ((Tv i).trans t₀) I J small big apart F hom geoI.irreducible.ne_zero geoJ
    (((rank _ _ goodJ.1.2).1).trans branch.choose_spec.1) data short
  exact localBox.weaken (mul_le_mul_of_nonneg_right (by linarith [Cv i]) (Real.rpow_nonneg bp.le _))

/-- In ten or more effective coordinates all vertex directions are
affordable. Coefficient reconstruction gives the sharp original projective
count at every relative height. -/
theorem sharp_of_residueCertificate (K : Type) [Field K] [NumberField K] (n N : ℕ)
    (eight : 8≤N) (fit : N+2≤n) (cert : residueCertificate K n N) :
    sharp K n (fun F _ ↦ pencilCase F N (fun P ↦ ¬P.regularModRadical)) := by
  apply sharp_of_scaledIntegralBoxes K n _ (fun geo nz branch ↦ RegularPencil.pencilCase_scale geo.1 nz branch)
  intro A oneA
  obtain ⟨c,cp,T,boxes⟩ := integralBox K n N (by omega) (by omega) fit cert A 1 oneA le_rfl
  refine ⟨c,cp,T,?_⟩
  intro B high F hom width g geo branch
  exact boxes B high F hom width geo branch (by omega)

/-- For effective dimension nine, the ambient nine-coordinate base is `Claim.cubicSevenfolds`.
In larger ambients the short-line induction and the strong coefficient
cutoff complete the passage from the original box to projective height. -/
theorem nine_of_residueCertificates (seven : Claim.cubicSevenfolds) (K : Type) [Field K] [NumberField K]
    (cert : ∀ n,10≤n → residueCertificate K n 7) (n : ℕ) :
    withEpsilon K n (fun F _ ↦ pencilCase F 7 (fun P ↦ ¬P.regularModRadical)) := by
  apply ninePencil_of_shortFree seven K (fun P ↦ ¬P.regularModRadical) _ n
  intro j ten
  have raw := shortFreeSharp_of_integralBoxes K j ten (fun F ↦ pencilCase F 7 (fun P ↦ ¬P.regularModRadical))
    (fun geo nz branch ↦ RegularPencil.pencilCase_scale geo.1 nz branch)
  have small : ∃ M≥(1:ℝ),sharp K j (fun F B ↦ pencilCase F 7 (fun P ↦ ¬P.regularModRadical) ∧
      coeffHeight F≤B^(19/25:ℝ) ∧ shortFree F (M*B)) := by
    apply raw
    intro A oneA
    obtain ⟨c,cp,T,boxes⟩ := integralBox K j 7 ten le_rfl (by omega) (cert j ten) 2 A (by norm_num) oneA
    refine ⟨c,cp,A,oneA,T,?_⟩
    intro B high F hom width g geo branch coeff free
    exact boxes B high F hom width geo branch (fun _ ↦ ⟨coeff,free⟩)
  obtain ⟨M,mo,count⟩ := small
  refine ⟨M,mo,((strongCoefficientCutoff_proved K j).union count.withEpsilon).monoFamily ?_⟩
  rintro F B _ ⟨branch,free⟩
  by_cases big : B^(19/25:ℝ) ≤ coeffHeight F
  · exact Or.inl ⟨by omega,big⟩
  · exact Or.inr ⟨branch,le_of_not_ge big,free⟩

/-- Combining the two-prime box theorem with `Claim.largeRegularModuloRadical`,
`Claim.cubicSevenfolds`, coefficient cutoff and vertex induction reduces the entire
`Claim.movingRadicals` inference to the finite-field row data at good primes of moving cubics. -/
theorem movingRadicals_of_residueCertificates (regular : Claim.largeRegularModuloRadical)
    (seven : Claim.cubicSevenfolds)
    (cert : ∀ (K : Type) [Field K] [NumberField K] (n N : ℕ),10≤n → 7≤N → N+2≤n →
      residueCertificate K n N) : Claim.movingRadicals := by
  apply (movingRadicals_iff_movingOnly regular).mpr
  intro K _ _ n
  have atNine := nine_of_residueCertificates seven K (fun j ten ↦ cert K j 7 ten le_rfl (by omega)) n
  let widths := (Finset.range (n+1)).filter fun N ↦ 8≤N ∧ N+2≤n
  have atWidth (i : widths) := sharp_of_residueCertificate K n i.val
    (Finset.mem_filter.mp i.property).2.1 (Finset.mem_filter.mp i.property).2.2
    (cert K n i.val (by have := (Finset.mem_filter.mp i.property).2; omega)
      (by have := (Finset.mem_filter.mp i.property).2; omega) (Finset.mem_filter.mp i.property).2.2)
  choose C cp estimate using atWidth
  let S := ∑ i : widths,C i
  have positive : 0≤S := Finset.sum_nonneg fun i _ ↦ (cp i).le
  have above : sharp K n (fun F _ ↦ ∃ N≥8,pencilCase F N (fun P ↦ ¬P.regularModRadical)) := by
    refine ⟨S+1,by linarith,?_⟩
    rintro F geo B two ⟨N,wide,branch⟩
    have fit : N+2≤n := branch.choose_spec.1 ▸ effective_le_variables F
    let i : widths := ⟨N,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),wide,fit⟩⟩
    have small : C i≤S := Finset.single_le_sum (fun j _ ↦ (cp j).le) (Finset.mem_univ i)
    exact (estimate i F geo B two branch).weaken (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have moving {F : Poly K n} {m : ℕ} (form : pencilCase F m (fun _ ↦ True))
      (away : ¬∃ i,pencilCase F i Pencil.regularModRadical) : pencilCase F m (fun P ↦ ¬P.regularModRadical) := by
    obtain ⟨P,eff,model,floor,_⟩ := form
    exact ⟨P,eff,model,floor,fun h ↦ away ⟨m,P,eff,model,floor,h⟩⟩
  refine ⟨(atNine.union above.withEpsilon).monoFamily ?_,?_⟩
  · rintro F B _ ⟨⟨m,wide,form⟩,away⟩
    by_cases nine : m=7
    · exact Or.inl (nine ▸ moving form away)
    · exact Or.inr ⟨m,by omega,moving form away⟩
  · obtain ⟨C,pos,all⟩ := above
    refine ⟨C,pos,?_⟩
    rintro F geo B high ⟨⟨m,wide,form⟩,away⟩
    exact all F geo B high ⟨m,wide,moving form away⟩

end DimensionGrowth.MovingRadical
