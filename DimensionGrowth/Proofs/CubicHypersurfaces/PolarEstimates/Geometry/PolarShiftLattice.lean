/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MidpointDisplacementScaling
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MidpointShiftCertificate
import DimensionGrowth.Proofs.Arithmetic.GoodReduction.TangentResidueScale
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularOrConicalSections

/-! Arithmetic exceptional directions on the actual small-prime lattice in the polar pencil
estimates in singular codimension four. The inverse-ideal scalar can be chosen for a nonprincipal
prime ideal. Its archimedean loss is fixed before the cubic or the box. -/

public noncomputable section
open MvPolynomial NumberField Module
open scoped Classical
namespace DimensionGrowth

/-- A cone estimate on a fixed enlargement of the balanced integral box
pulls back to the original small-prime lattice. The scalar is common to
all the shifts and all the cones. -/
theorem shiftPool_coneTransfer (K : Type) [Field K] [NumberField K] :
    ∃ c ≥ (1:ℝ), ∀ (n : ℕ) (B : ℝ), 1≤B →
      ∀ I ∈ primeDyad K (B^(4/5:ℝ)), ∀ (S : Set (Vec K n)) (U : ℝ),
        (∀ (s : K), s≠0 → ∀ x∈S, s • x ∈ S) →
        CardBound {x ∈ integralBox K n (c*B^(1/5:ℝ)) | x∈S} U →
        CardBound {h ∈ shiftPool (K:=K) n I B | (fun i ↦ (h i : K))∈S} U := by
  obtain ⟨c,hc,choose⟩ := shortInverseIdealScalar K
  refine ⟨c,hc,?_⟩
  intro n B bo I small S U cone count
  obtain ⟨s,ns,inv,arch⟩ := choose I small.1
  obtain ⟨integral,_⟩ := inverseIdealScalar_square I small.1 s inv
  let push (h : Vec (𝓞 K) n) : Vec K n := s • (fun i ↦ (h i:K))
  have inj : Function.Injective push := fun x y eq ↦ funext fun i ↦ RingOfIntegers.coe_injective
    ((mul_right_inj' ns).mp (congrFun eq i))
  have bp := zero_lt_one.trans_le bo
  have cp := zero_lt_one.trans_le hc
  have ip := (Real.rpow_pos_of_pos bp (4/5:ℝ)).trans_le small.2.2.1
  have size : c/I.absNorm*B ≤ c*B^(1/5:ℝ) := by
    rw [div_mul_eq_mul_div,div_le_iff₀ ip]
    calc c*B = c*B^(1/5:ℝ)*B^(4/5:ℝ) := by rw [mul_assoc,←Real.rpow_add bp]; norm_num
         _ ≤ _ := mul_le_mul_of_nonneg_left small.2.2.1 (by positivity)
  have maps : Set.MapsTo push {h ∈ shiftPool (K:=K) n I B | (fun i ↦ (h i : K))∈S}
      {x ∈ integralBox K n (c*B^(1/5:ℝ)) | x∈S} := by
    rintro h ⟨pool,inS⟩
    refine ⟨⟨fun i ↦ ?_,fun i v ↦ ?_⟩,cone s ns _ inS⟩
    · obtain ⟨z,eq⟩ := integral _ (pool.1 i)
      change IsIntegral ℤ (s*(h i:K))
      exact eq ▸ z.isIntegral_coe
    · change (v (s*(h i:K)))^finrank ℚ K ≤ _
      rw [map_mul,mul_pow]
      exact (mul_le_mul (arch v) (pool.2.2 i v) (pow_nonneg (apply_nonneg ..) _)
        (div_nonneg cp.le ip.le)).trans size
  exact ⟨Set.Finite.of_injOn maps inj.injOn count.1,
    (Nat.cast_le.mpr (Set.ncard_le_ncard_of_injOn _ maps inj.injOn count.1)).trans count.2⟩

/-- The exceptional direction bound at displacement width O_K(L) controls the midpoint shifts in
every small-prime lattice. -/
theorem exceptionalT_trueShifts (trueDirections : Claim.originalExceptionalDirections)
    (K : Type) [Field K] [NumberField K] (n b : ℕ) (η : ℝ)
    (hn : 10≤n) (ambient : n=b+6) (loss : 0<η) :
    ∃ C : ℝ, ∀ (f : Poly K n) (B : ℝ),
      geoForm 3 f → singularCodim f 4 → n-effective f<b → 1≤B →
      ∀ I ∈ primeDyad K (B^(4/5:ℝ)), CardBound {h ∈ shiftPool (K:=K) n I B |
        geomGrid (exceptionalT (geometric f) b) (fun i ↦ (h i:K))} (C*(B^(1/5:ℝ))^((n:ℝ)-3+η)) := by
  obtain ⟨c,co,transfer⟩ := shiftPool_coneTransfer K
  obtain ⟨D,bound⟩ := trueDirections K n b η hn ambient loss
  let e := (n:ℝ)-3+η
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
theorem exceptionalT_passingShifts (trueDirections : Claim.originalExceptionalDirections)
    (K : Type) [Field K] [NumberField K] (n b : ℕ) (η : ℝ)
    (hn : 10≤n) (ambient : n=b+6) (loss : 0<η) :
    ∃ C : ℝ, ∀ (F : Poly (𝓞 K) n) (B : ℝ), let f := map (algebraMap (𝓞 K) K) F
      geoForm 3 f → singularCodim f 4 → n-effective f<b → 1≤B →
      ∀ I ∈ primeDyad K (B^(4/5:ℝ)), ∀ (J : Ideal (𝓞 K)),
        ∀ (k : Type) [Field k] [IsAlgClosed k] (ρ : 𝓞 K →+* k), RingHom.ker ρ=J →
        CardBound {h ∈ shiftPool (K:=K) n I B | preservesPolarShift K F h J ∧
          ρ ∘ h ∈ exceptionalT (map ρ F) b} (C*(B^(1/5:ℝ))^((n:ℝ)-3+η)) := by
  obtain ⟨C,bound⟩ := exceptionalT_trueShifts trueDirections K n b η hn ambient loss
  refine ⟨C,?_⟩
  intro F B f geo cod vertex bo I small J k _ _ ρ ker
  apply (bound f B geo cod vertex bo I small).subset
  rintro h ⟨pool,kept,bad⟩
  refine ⟨pool,?_⟩
  have orig := (preservesPolarShift_exceptionalT kept ρ ker b).mp bad
  change ((algebraMap K (Alg K)).comp (algebraMap (𝓞 K) K)) ∘ h ∈
    exceptionalT (map (algebraMap K (Alg K)) (map (algebraMap (𝓞 K) K) F)) b
  rwa [map_map]

end DimensionGrowth
