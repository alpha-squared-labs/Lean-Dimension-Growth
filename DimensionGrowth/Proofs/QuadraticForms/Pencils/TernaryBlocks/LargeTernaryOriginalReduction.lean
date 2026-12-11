/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.TernaryBlocks.LargeTernaryFlagSection
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.TernaryBlocks.LargeTernarySectionWidth
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicGeometrySpecialization
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.ResidueCubicQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.VertexDisplacements

/-! Quantitative specialization of the given number-field `Claim.largeTernaryBlock` shape in
the original variables, including every vertex. The output presentation
is over the actual target field. -/

public noncomputable section
open Matrix Module MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth

/-- A full-effective section of equal effective dimension is an actual
quotient at the level of cubic values, in each characteristic different
from two and three. Both the ambient space and the section can be defined
over an arbitrary field. -/
theorem largeTernary_liftSection {k : Type} [Field k] [NeZero (2:k)] [NeZero (3:k)] {n m : ℕ}
    {F : Poly k n} (hom : F.IsHomogeneous 3) (J : Vec k (m+3) →ₗ[k] Vec k n)
    (old : effective F=m+3) (full : effective (linearPullback J F)=m+3)
    (shape : ternaryBlock (linearPullback J F) m false) : ternaryBlock F m false := by
  let D := Fintype.linearCombination k (fun i ↦ pderiv i F)
  have dim : finrank k D.range=m+3 := by rw [show D.range=_ from Fintype.range_linearCombination ..];exact old
  let e := (finBasisOfFinrankEq k D.range dim).equivFun
  let L := e.toLinearMap.comp D.rangeRestrict
  have zero (v) (h : L v=0) : v∈vertex F := congrArg Subtype.val (e.map_eq_zero_iff.mp h)
  let G := linearPullback J F
  let V := LinearMap.ker (Fintype.linearCombination k (fun i ↦ pderiv i G))
  have num : effective G+finrank k V=m+3 := (vertex_kernel_rank G).2
  have bot : V=⊥ := Submodule.finrank_eq_zero.mp (by change effective G=m+3 at full;omega)
  have inj : Function.Injective (L.comp J) := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr (by
    intro v h
    have atV := zero _ h
    have killed : v∈V := by
      change polar (linearPullback J F) v=0
      rw [polar_linearPullback,show polar F (J v)=0 from atV,map_zero]
    exact (bot ▸ killed : v∈(⊥ : Submodule k _))))
  let g := LinearEquiv.ofBijective (L.comp J) ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp inj⟩
  let P := g.symm.toLinearMap.comp L
  have right (v) : P (J v)=v := g.symm_apply_apply v
  have values (x) : eval x F=eval (P x) G := by
    have killed : L (x-J (P x))=0 := by rw [map_sub,show L (J (P x))=L x from g.apply_symm_apply _,sub_self]
    have shifted := cubic_eval_add_vertex hom (zero _ killed) (J (P x))
    rw [show J (P x)+(x-J (P x))=x by abel] at shifted
    exact shifted.trans (eval_linearPullback J _ F).symm
  obtain ⟨M,B,c,sym,det,bh,ch,rk,binary,A,onto,model⟩ := shape
  exact ⟨M,B,c,sym,det,bh,ch,rk,binary,A.comp P,onto.comp (fun v ↦ ⟨J v,right v⟩),fun x ↦ (values x).trans (model _)⟩

/-- A bounded-norm exceptional element of the ground ring of integers retains the ternary block in
`Claim.nineVariableRationalModel` and `Claim.largeTernaryBlock` over each target field avoiding
it. The exponent depends only on K and the two ambient dimensions. -/
theorem ternaryBlock_groundReduction (K : Type) [Field K] [NumberField K] (n m : ℕ) (hm : 6≤m) :
    ∃ D : ℕ,∀ (F : Poly (𝓞 K) n) (T : ℝ),2≤T → F.IsHomogeneous 3 →
      (∀ v,integralWidth (F.coeff v:K) T) → let f := map (algebraMap (𝓞 K) K) F
      geoForm 3 f → effective f=m+3 → ternaryBlock f m false →
      ∃ w : 𝓞 K,w≠0 ∧ ((Ideal.span {w}).absNorm:ℝ)≤T^D ∧
        ∀ (k : Type) [Field k] [NeZero (2:k)] (ρ : 𝓞 K →+* k),ρ w≠0 → ternaryBlock (map ρ F) m false := by
  by_cases large : 5≤n
  · obtain ⟨d,hd,sectionBound⟩ := largeTernary_boundedAdaptedSection K n large
    obtain ⟨u,du⟩ := exists_nat_ge d
    let p := u+1
    obtain ⟨b,hb,coefficient⟩ := LargeTernarySection.polynomial_width K n (m+3)
    let q := p*b
    have pq : p≤q := by dsimp [q];nlinarith
    obtain ⟨a,adapt⟩ := largeTernary_adaptedReductionCertificate K m
    obtain ⟨b₀,ambient⟩ := cubicGeometry_reductionCertificate K n
    obtain ⟨b₁,sectionRank⟩ := cubicGeometry_reductionCertificate K (m+3)
    let c := (Ideal.span {(3:𝓞 K)}).absNorm
    refine ⟨c+q*a+b₀+q*b₁,?_⟩
    intro F T big hom width f geo old shape
    have bo : 1≤T := by linarith
    have pos := zero_lt_one.trans_le bo
    let ι := algebraMap (𝓞 K) K
    have coeff : largeCoefficients f T := by
      intro v _
      simpa only [f,coeff_map] using width v
    obtain ⟨J,jw,full,M,B,c₁,sym,det,bh,ch,rk,form⟩ := sectionBound T big m hm f geo coeff old shape
    let G := LargeTernarySection.polynomial J F
    have model {l : Type} [Field l] (φ : 𝓞 K →+* l) : map φ G=linearPullback (J.map φ).mulVecLin (map φ F) :=
      (LargeTernarySection.polynomial_map ..).trans (LargeTernarySection.polynomial_field ..)
    have gh : G.IsHomogeneous 3 := IsHomogeneous.of_map RingOfIntegers.coe_injective (model ι ▸ homogeneous_linearPullback _ geo.1)
    have baseP : T≤T^p := le_self_pow₀ bo (Nat.succ_ne_zero _)
    have dP : T^d≤T^p := by
      rw [←Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le bo (du.trans (by dsimp [p];push_cast;linarith))
    have widthG (v) : integralWidth (G.coeff v:K) (T^q) := by
      rw [show q=p*b from rfl,pow_mul]
      exact coefficient (T^p) (big.trans baseP) J F hom.totalDegree_le
        (fun i j ↦ ⟨(jw i j).1,fun w ↦ ((jw i j).2 w).trans dP⟩)
        (fun v ↦ ⟨(width v).1,fun w ↦ ((width v).2 w).trans baseP⟩) v
    have bigQ := big.trans (baseP.trans (pow_le_pow_right₀ bo pq))
    obtain ⟨v,nv,sv,keep⟩ := adapt G (T^q) bigQ gh widthG M B c₁ sym det bh ch rk (by simpa only [model] using form)
    obtain ⟨x,nx,sx,kx⟩ := ambient F T big hom.totalDegree_le (fun i _ ↦ width i)
    obtain ⟨z,nz,sz,kz⟩ := sectionRank G (T^q) bigQ gh.totalDegree_le (fun i _ ↦ widthG i)
    have nc : (3:𝓞 K)≠0 := by norm_num
    have small : (c:ℝ)≤T^c := (show (c:ℝ)≤(2:ℝ)^c by exact_mod_cast (show c<2^c from Nat.lt_two_pow_self).le).trans
      (pow_le_pow_left₀ (by norm_num) big _)
    refine ⟨3*v*x*z,mul_ne_zero (mul_ne_zero (mul_ne_zero nc nv) nx) nz,?_,?_⟩
    · simp only [←Ideal.span_singleton_mul_span_singleton,map_mul,Nat.cast_mul,pow_add,pow_mul T q a,pow_mul T q b₁]
      exact mul_le_mul (mul_le_mul (mul_le_mul small sv (Nat.cast_nonneg _) (pow_nonneg pos.le _)) sx
        (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg pos.le _) (pow_nonneg (pow_nonneg pos.le _) _))) sz
        (Nat.cast_nonneg _) (by positivity)
    · intro k _ _ ρ good
      rw [map_mul,map_mul,map_mul,mul_ne_zero_iff,mul_ne_zero_iff,mul_ne_zero_iff] at good
      let : NeZero (3:k) := ⟨by simpa only [map_ofNat] using good.1.1.1⟩
      have ef : effective (map ρ F)=m+3 := (kx k ρ good.1.2).1.trans old
      have eg := (kz k ρ good.2).1
      rw [model,model] at eg
      have result := keep k ρ good.1.1.2
      rw [model] at result
      exact largeTernary_liftSection (hom.map ρ) (J.map ρ).mulVecLin ef (eg.trans full) result
  · refine ⟨0,?_⟩
    intro F T big hom width f geo old shape
    have upper := effective_le_variables f
    omega

/-- A bounded-norm exceptional element of the ground ring of integers
retains the `Claim.largeTernaryBlock` presentation over every actual target field avoiding it.
The exponent depends only on K and the two ambient dimensions. -/
theorem largeTernary_originalReductionCertificate (K : Type) [Field K] [NumberField K] (n m : ℕ) (hm : 7≤m) :
    ∃ D : ℕ,∀ (F : Poly (𝓞 K) n) (T : ℝ),2≤T → F.IsHomogeneous 3 →
      (∀ v,integralWidth (F.coeff v:K) T) → let f := map (algebraMap (𝓞 K) K) F
      geoForm 3 f → effective f=m+3 → ternaryBlock f m false →
      ∃ w : 𝓞 K,w≠0 ∧ ((Ideal.span {w}).absNorm:ℝ)≤T^D ∧
        ∀ (k : Type) [Field k] [NeZero (2:k)] (ρ : 𝓞 K →+* k),ρ w≠0 → ternaryBlock (map ρ F) m false :=
  ternaryBlock_groundReduction K n m (by omega)

end DimensionGrowth
