/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.PositiveFlagVertexShiftPrime
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.NormalFlagQuadricComponent
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricLocalRowsOriginal

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.PositiveFlagLocalPrime
public import DimensionGrowth.Sharp.FlagPrime
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.PositiveFlagGeometryPrime
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.PositiveFlagVertexShiftPrime
import Mathlib.Tactic

/-! Exact endpoint. Adapted from PositiveFlagLocalPrime. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth.SharpFlag

def Geometry : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (_hn : 10 ≤ n) (A W : ℝ) (_one : 1 ≤ A) (_outer : 1 ≤ W) (p₀ : ℕ) (d : ℝ),
    ∃ C B₀ : ℝ, 1 ≤ C ∧ ∀ (F : Poly (𝓞 K) n) (H D : Submodule K (Vec K n)) (B : ℝ),
      B₀ ≤ B → let f := map (algebraMap (𝓞 K) K) F
      geoForm 3 f → 8 ≤ effective f → singularCodim f 3 →
      largeCoefficients f (A*B^(19/25:ℝ)) → finrank K H+1=n →
      planeHeight H ≤ A*B^A → D ≠ ⊤ → planeHeight D ≤ A*B^A → positiveBinaryFlag (geometric f) (baseSpace H) →
      ∀ I ∈ primeDyad K (B^(4/5:ℝ)), ∀ b : 𝓞 K, b ≠ 0 → ((Ideal.span {b}).absNorm:ℝ) ≤ B^d →
        ∃ J ∈ primeDyad K (B^(6/5:ℝ)), J ≠ I ∧ b ∉ J ∧
          sharpShiftCount D I J B C ∧ positiveFlagReductionAt F H p₀ J ∧ positiveFlagGeometryAt F H J

theorem geometryPrime : Geometry := by
  intro K _ _ n hn A W one outer p₀ d
  obtain ⟨u,hu,cap⟩ := constant_times_power_bound A (19/25)
  obtain ⟨e,test⟩ := cubicGeometry_reductionCertificate K n
  obtain ⟨C,B₁,oc,primes⟩ := prime K n hn A W one outer (max p₀ 3) (u*e+d)
  refine ⟨C,max 2 B₁,oc,?_⟩
  intro F H D B high f geo effectiveF cod coeff hyper hH neD hD positive I inI b nb normB
  obtain ⟨big,h₁⟩ := max_le_iff.mp high
  have bp : 0 < B := by linarith
  have bo : 1 ≤ B := by linarith
  have scale : 2 ≤ B^u := big.trans (by simpa using Real.rpow_le_rpow_of_exponent_le bo hu)
  have hom : F.IsHomogeneous 3 := IsHomogeneous.of_map RingOfIntegers.coe_injective geo.1
  have width (v) (hv : v ∈ F.support) : integralWidth (F.coeff v : K) (B^u) := by
    have mem : v ∈ f.support := by simpa only [f,support_map_of_injective F RingOfIntegers.coe_injective] using hv
    have narrow : integralWidth (F.coeff v : K) (A*B^(19/25:ℝ)) := by simpa only [f,coeff_map] using coeff v mem
    exact ⟨narrow.1,fun w ↦ (narrow.2 w).trans (cap B big)⟩
  obtain ⟨z,nz,sz,keep⟩ := test F (B^u) scale hom.totalDegree_le width
  have bound : ((Ideal.span {z*b}).absNorm:ℝ) ≤ B^(u*e+d) := by
    rw [←Ideal.span_singleton_mul_span_singleton,map_mul,Nat.cast_mul,Real.rpow_add bp,Real.rpow_mul_natCast bp.le]
    exact mul_le_mul sz normB (Nat.cast_nonneg _) (pow_nonneg (Real.rpow_nonneg bp.le _) _)
  obtain ⟨J,inJ,neq,out,est,flag⟩ := primes F H D B h₁ geo coeff hyper hH neD hD positive I inI (z*b) (mul_ne_zero nz nb) bound
  refine ⟨J,inJ,neq,fun h ↦ out (J.mul_mem_left z h),est,?_,?_⟩
  · intro k _ φ residue
    obtain ⟨char,data⟩ := flag k φ residue
    exact ⟨(le_max_left ..).trans_lt char,data⟩
  intro k _ φ residue f₀ g
  obtain ⟨char,good,pos,ground,_⟩ := flag k φ residue
  obtain ⟨rank,dim⟩ := keep k φ (fun zero ↦ out (J.mul_mem_right b (residue ▸ zero)))
  obtain ⟨j,orig,amb⟩ := cod
  have red : affineDim (singularCone (geometric g)) = j := dim.trans orig
  have charTwo : 2 < ringChar (Alg k) := (show 2 < ringChar k by omega).trans_eq (Algebra.ringChar_eq k (Alg k))
  let : NeZero (2:Alg k) := ⟨fun zero ↦ charTwo.not_ge (Nat.le_of_dvd (by decide : 0<2)
    ((ringChar.spec (Alg k) 2).mp (by simpa using zero)))⟩
  obtain ⟨A',S,R,normal,span,three,_⟩ := pos
  refine ⟨rank,⟨j,red,amb⟩,?_⟩
  rw [ground]
  exact normalFlag_maximalComponents (good.1.map _) normal three span
    ((effective_baseChange (E:=Alg k) g).symm ▸ rank.symm ▸ effectiveF) (by omega) red



def LocalVertex : Prop :=
  ∀ (K : Type) [Field K] [NumberField K]
    (n : ℕ) (_hn : 10 ≤ n) (A W : ℝ) (_one : 1 ≤ A) (_outer : 1 ≤ W) (p₀ : ℕ) (d : ℝ),
    ∃ C B₀ : ℝ, 1 ≤ C ∧ ∀ (F : Poly (𝓞 K) n) (H : Submodule K (Vec K n)) (B : ℝ),
      B₀ ≤ B → let f := MvPolynomial.map (algebraMap (𝓞 K) K) F
      let E := sectionVertexSpace f H
      geoForm 3 f → 8 ≤ effective f → singularCodim f 3 → largeCoefficients f (A*B^(19/25:ℝ)) → finrank K H+1=n →
      planeHeight H ≤ A*B^A → planeHeight E ≤ A*B^A → positiveBinaryFlag (geometric f) (baseSpace H) →
      ∀ I ∈ primeDyad K (B^(4/5:ℝ)), ∀ b : 𝓞 K, b≠0 → ((Ideal.span {b}).absNorm:ℝ) ≤ B^d →
        ∃ J ∈ primeDyad K (B^(6/5:ℝ)), J≠I ∧ b∉J ∧ sharpShiftCount E I J B C ∧
          positiveFlagReductionAt F H p₀ J ∧ positiveFlagGeometryAt F H J ∧ sectionVertexReductionAt F H J

theorem vertexPrime : LocalVertex := by
  intro K _ _ n hn A W one outer p₀ d
  obtain ⟨t,_,certificate⟩ := sectionVertex_saturatedCertificate K n A
  obtain ⟨C,B₁,oneC,primes⟩ := geometryPrime K n hn A W one outer (max p₀ 2) (t+d)
  refine ⟨C,max 2 B₁,oneC,?_⟩
  intro F H B high f E geo rank cod coeff hyper hH hE positive I inI b nb norm
  obtain ⟨two,big⟩ := max_le_iff.mp high
  have bp : 0 < B := by linarith
  have intHom : F.IsHomogeneous 3 := IsHomogeneous.of_map RingOfIntegers.coe_injective geo.1
  obtain ⟨z,nz,hz,keep⟩ := certificate F H B two intHom coeff hyper hH hE
  have budget : ((Ideal.span {z*b}).absNorm:ℝ) ≤ B^(t+d) := by
    rw [←Ideal.span_singleton_mul_span_singleton,map_mul,Nat.cast_mul,Real.rpow_add bp]
    exact mul_le_mul hz norm (Nat.cast_nonneg _) (Real.rpow_nonneg bp.le _)
  have neE : E ≠ ⊤ := by
    have sub : E ≤ H := fun _ h ↦ h.1
    intro eq
    have he := Submodule.finrank_mono sub
    rw [eq,finrank_top,finrank_fin_fun] at he
    omega
  obtain ⟨J,inJ,neq,retained,estimates,flags,geometry⟩ := primes F H E B big geo rank cod coeff hyper hH neE hE positive
    I inI (z*b) (mul_ne_zero nz nb) budget
  have sz : z∉J := fun h ↦ retained (J.mul_mem_right _ h)
  refine ⟨J,inJ,neq,fun h ↦ retained (J.mul_mem_left _ h),estimates,?_,geometry,?_⟩
  · intro k _ φ res
    have flag := flags k φ res
    exact ⟨(le_max_left ..).trans_lt flag.1,flag.2⟩
  · intro k _ φ res r Eₖ E'
    have char : 2 < ringChar k := (le_max_right ..).trans_lt (flags k φ res).1
    have char' := char.trans_eq (Algebra.ringChar_eq k (Alg k))
    let : NeZero (2:k) := ⟨fun z ↦ char.not_ge (Nat.le_of_dvd (by decide) ((ringChar.spec k 2).mp (by simpa using z)))⟩
    let : NeZero (2:Alg k) := ⟨fun z ↦ char'.not_ge
      (Nat.le_of_dvd (by decide) ((ringChar.spec (Alg k) 2).mp (by simpa using z)))⟩
    have g : φ z≠0 := fun zero ↦ sz (res ▸ zero)
    have gr : r z≠0 := fun zero ↦ g ((algebraMap k (Alg k)).injective (zero.trans (map_zero _).symm))
    have eqRes : RingHom.ker r=J := by
      rw [←res]
      ext t
      change algebraMap k (Alg k) (φ t)=0 ↔ φ t=0
      exact map_eq_zero_iff _ (algebraMap k (Alg k)).injective
    have ground : integralPlaneReduction E φ=Eₖ := keep k φ g
    have geom : integralPlaneReduction E r=E' := by
      dsimp only [E',geometric]
      rw [MvPolynomial.map_map]
      exact keep (Alg k) r gr
    let : J.IsMaximal := inJ.2.1.isMaximal inJ.1
    exact ⟨ground,geom,ground ▸ (integralPlaneReduction_fieldExtension (l:=Alg k) E φ).trans geom,fun h ↦
      geom ▸ inReduction_iff_integralPlaneReduction E r eqRes h⟩



theorem localPrime
    (rows : Claim.quadricLocalRows) (K : Type) [Field K] [NumberField K] (n s : ℕ)
    (_hn : 10 ≤ n) (hs : 10 ≤ s) (A W : ℝ) (one : 1 ≤ A) (outer : 1 ≤ W) (p₀ : ℕ) (d : ℝ) :
    ∃ (C B₀ Cₗ : ℝ) (b : ℕ), 1 ≤ C ∧ ∀ (F : Poly (𝓞 K) n) (H : Submodule K (Vec K n)) (B : ℝ),
      B₀ ≤ B → let f := map (algebraMap (𝓞 K) K) F
      let E := sectionVertexSpace f H
      geoForm 3 f → effective f=s → singularCodim f 3 → largeCoefficients f (A*B^(19/25:ℝ)) →
      finrank K H+1=n → planeHeight H ≤ A*B^A → planeHeight E ≤ A*B^A →
      positiveBinaryFlag (geometric f) (baseSpace H) → ∀ I ∈ primeDyad K (B^(4/5:ℝ)),
      ∀ t : 𝓞 K, t ≠ 0 → ((Ideal.span {t}).absNorm:ℝ) ≤ B^d →
        ∃ J ∈ primeDyad K (B^(6/5:ℝ)), J ≠ I ∧ t ∉ J ∧ sharpShiftCount E I J B C ∧
          positiveFlagReductionAt F H p₀ J ∧ positiveFlagGeometryAt F H J ∧ sectionVertexReductionAt F H J ∧
          positiveFlagLocalRowsAt F H J Cₗ b := by
  obtain ⟨Cₗ,b,p,localRows⟩ := positiveFlagLocalRows_of_rank rows n s hs
  obtain ⟨C,B₁,oc,primes⟩ := vertexPrime K n (by omega) A W one outer (max p p₀) d
  refine ⟨C,B₁,Cₗ,b,oc,?_⟩
  intro F H B big f E geo full cod coeff hyper hH hE flag I inI t nz ht
  obtain ⟨J,inJ,neq,avoid,est,retain,geometry,vertex⟩ :=
    primes F H B big geo ((show 8 ≤ s by omega).trans_eq full.symm) cod coeff hyper hH hE flag I inI t nz ht
  have keep {q : ℕ} (le : q ≤ max p p₀) : positiveFlagReductionAt F H q J := by
    intro k _ φ res
    obtain ⟨larger,data⟩ := retain k φ res
    exact ⟨le.trans_lt larger,data⟩
  exact ⟨J,inJ,neq,avoid,est,keep (le_max_right ..),geometry,vertex,
    localRows K F H J full (keep (le_max_left ..)) geometry vertex⟩

end DimensionGrowth.SharpFlag
