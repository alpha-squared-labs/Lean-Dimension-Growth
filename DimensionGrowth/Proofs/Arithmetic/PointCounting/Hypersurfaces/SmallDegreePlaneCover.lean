/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularPlanePrimeFamily
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.DeterminantMethod.SmoothPlanePrimeSections
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Tactic

/-! Variable-degree plane curves below the logarithmic threshold.
The sum of the degrees of the covering equations is bounded before
the curve or its degree is chosen. -/

public noncomputable section
open MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth

/-- Assemble a low-degree plane cover on a specified portion of the
height ball. The numerator of the height exponent enters only through
the prime norm required for one smooth residue class. -/
theorem smallDegreePlane_coverCostOfSmoothClasses (K : Type) [Field K] [NumberField K]
    (e : ℝ) (ep : 0≤e) (domain : ℝ → Set (Point K 3))
    (classes : ∀ {A : ℝ}, 1≤A → ∃ D≥(1:ℝ), ∀ {δ u : ℕ} {F : Poly K 3} {B : ℝ}
      (model : PlaneCurveIntegralFrame F δ A), F.IsHomogeneous δ → Irreducible F →
      2≤δ → δ≤u → 2≤B → 2*(δ:ℝ)+Real.log B≤u →
      ∀ (P : Ideal (𝓞 K)) (maximal : P.IsMaximal), P≠⊥ → A<P.absNorm → D*B^(e/(δ:ℝ))≤P.absNorm →
        ∃ cuts : Finset (Poly K 3), cuts.card≤2*δ*P.absNorm ∧
          (∀ H∈cuts, H.IsHomogeneous (δ+u+1) ∧ ¬F∣H) ∧
          ∀ p∈model.lowPoints B P maximal 2, p∈domain B → ∃ H∈cuts, p∈hypersurface H) :
    ∃ C≥(1:ℝ), ∀ {δ : ℕ} (F : Poly K 3) (B : ℝ), F.IsHomogeneous δ → Irreducible F →
      2≤δ → 2≤B → let L := 1+Real.log B; (δ:ℝ)≤3*L →
      ∃ (r : ℕ) (T : Finset (Poly K 3)), 0<r ∧
        (T.card:ℝ)*r≤C*δ*B^(e/(δ:ℝ))*L^9 ∧ (∀ H∈T, H.IsHomogeneous r ∧ ¬F∣H) ∧
        ∀ p∈atHeight (hypersurface F) B, p∈domain B → ∃ H∈T, p∈hypersurface H := by
  obtain ⟨M,mOne,A,aOne,singular⟩ := smallDegreePlane_singularFamily K
  obtain ⟨D,dOne,atPrime⟩ := classes aOne
  let J := max M D
  have jOne : 1≤J := mOne.trans (le_max_left ..)
  have mj : 1≤M*J := one_le_mul_of_one_le_of_one_le mOne jOne
  refine ⟨60*(M*J),by linarith,?_⟩
  intro δ F B hom irr dtwo btwo L small
  let a := e/(δ:ℝ)
  let R := B^a
  let Q := J*L^4*R
  let u := δ+δ+⌈L⌉₊
  let t := δ+u
  have bOne : 1≤B := by linarith
  have lOne : 1≤L := le_add_of_nonneg_right (Real.log_nonneg bOne)
  have lp := zero_le_one.trans lOne
  have l4 : 1≤L^4 := one_le_pow₀ lOne
  have δpos : (0:ℝ)<δ := by exact_mod_cast (show 0<δ by omega)
  have δOne : (1:ℝ)≤δ := by exact_mod_cast (show 1≤δ by omega)
  have rOne : 1≤R := Real.one_le_rpow bOne (div_nonneg ep δpos.le)
  have Qlarge : M*L^4≤Q := (mul_le_mul_of_nonneg_right (le_max_left ..) (zero_le_one.trans l4)).trans
    (le_mul_of_one_le_right (mul_nonneg (zero_le_one.trans jOne) (zero_le_one.trans l4)) rOne)
  obtain ⟨model,S,H,card,primes,nH,hH,high⟩ := singular F B Q hom irr.ne_zero dtwo btwo small Qlarge
  have DQ : D*R≤Q := mul_le_mul_of_nonneg_right
    ((le_max_right M D).trans (le_mul_of_one_le_right (zero_le_one.trans jOne) l4)) (zero_le_one.trans rOne)
  have uLog : 2*(δ:ℝ)+Real.log B≤(u:ℝ) := by
    have l : L≤(⌈L⌉₊:ℝ) := Nat.le_ceil _
    dsimp only [u]; push_cast
    change 1+Real.log B≤_ at l
    linarith only [l,δpos]
  have rwidth : ((t+1:ℕ):ℝ)≤12*L := by
    have ceil := (Nat.ceil_lt_add_one lp).le
    dsimp only [t,u]; push_cast
    linarith only [ceil,small,lOne]
  have subBig (P : S) : P.val∈primeDyad K Q := (primes _ P.property).1
  have maximal (P : S) := (subBig P).2.1.isMaximal (subBig P).1
  have localCuts (P : S) := atPrime model hom irr dtwo (by dsimp only [u]; omega : δ≤u)
    btwo uLog P.val (maximal P) (subBig P).1 (primes _ P.property).2 (DQ.trans (subBig P).2.2.1)
  choose cuts num forms cover using localCuts
  let union := Finset.univ.biUnion cuts
  have per (P : S) : ((cuts P).card:ℝ)≤4*(δ:ℝ)*Q :=
    (show ((cuts P).card:ℝ)≤2*(δ:ℝ)*P.val.absNorm by exact_mod_cast num P).trans
      ((mul_le_mul_of_nonneg_left (subBig P).2.2.2 (by positivity : 0≤2*(δ:ℝ))).trans_eq (by ring))
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun P _ ↦ per P)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul] at sum
  have total : (union.card:ℝ)≤(S.card:ℝ)*(4*δ*Q) :=
    (by exact_mod_cast Finset.card_biUnion_le (s:=Finset.univ) (t:=cuts) : (union.card:ℝ)≤∑ P:S, ((cuts P).card:ℝ)).trans sum
  let G := H*X 0^(t+1-(δ-1))
  have notH : ¬F∣H := fun dvd ↦ (show ¬δ≤δ-1 by omega) ((hom.totalDegree irr.ne_zero).symm.trans_le
    ((totalDegree_le_of_dvd_of_isDomain dvd nH).trans hH.totalDegree_le))
  have notX : ¬F∣X (0:Fin 3) := by
    intro dvd
    have d := totalDegree_le_of_dvd_of_isDomain dvd (X_ne_zero _)
    rw [hom.totalDegree irr.ne_zero,totalDegree_X] at d
    omega
  have ghom : G.IsHomogeneous (t+1) := by
    convert hH.mul ((isHomogeneous_X K (0:Fin 3)).pow (t+1-(δ-1))) using 1
    dsimp only [t,u]; omega
  have proper : ¬F∣G := fun dvd ↦ (irr.prime.dvd_or_dvd dvd).elim notH (fun h ↦ notX (irr.prime.dvd_of_dvd_pow h))
  refine ⟨t+1,insert G union,Nat.succ_pos _,?_,?_,?_⟩
  · let W := M*J*(δ:ℝ)*L^8*R
    have unit : 1≤W := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le mj δOne) (one_le_pow₀ lOne)) rOne
    have qpos : 0≤Q := mul_nonneg (mul_nonneg (zero_le_one.trans jOne) (zero_le_one.trans l4)) (zero_le_one.trans rOne)
    have used : (union.card:ℝ)≤4*W := total.trans ((mul_le_mul_of_nonneg_right card
      (by positivity : 0≤4*(δ:ℝ)*Q)).trans_eq (by dsimp only [W,Q]; ring))
    have ins : ((insert G union).card:ℝ)≤(union.card:ℝ)+1 := by exact_mod_cast Finset.card_insert_le G union
    have full : ((insert G union).card:ℝ)≤5*W := by linarith only [unit,used,ins]
    exact (mul_le_mul full rwidth (Nat.cast_nonneg _) (by linarith only [unit] : 0≤5*W)).trans_eq
      (by dsimp only [W,R,a]; ring)
  · intro g hg
    rcases Finset.mem_insert.mp hg with rfl | incl
    · exact ⟨ghom,proper⟩
    · obtain ⟨P,_,incl⟩ := Finset.mem_biUnion.mp incl
      exact forms P g incl
  · intro p hp inDomain
    by_cases all : ∀ P (_ : P∈S) (hP : P.IsMaximal), residueOrderAtLeast P hP model.equation (model.x p) 2
    · have van : eval p.rep H=0 := high p hp all
      exact ⟨G,Finset.mem_insert_self ..,show eval p.rep G=0 from by change eval p.rep (H*_) = 0; rw [map_mul,van,zero_mul]⟩
    · push Not at all
      obtain ⟨P,hP,_,low⟩ := all
      let i : S := ⟨P,hP⟩
      obtain ⟨g,hg,on⟩ := cover i p ⟨hp,low⟩ inDomain
      exact ⟨g,Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hg⟩),on⟩

/-- Uniform in all irreducible plane curves of degree 2≤δ≤3(1+log B),
there is a proper covering family whose sum of degrees is at most
C_K δ B^(2/δ) (1+log B)^9. -/
theorem smallDegreePlane_coverCost (K : Type) [Field K] [NumberField K] :
    ∃ C≥(1:ℝ), ∀ {δ : ℕ} (F : Poly K 3) (B : ℝ), F.IsHomogeneous δ → Irreducible F →
      2≤δ → 2≤B → let L := 1+Real.log B; (δ:ℝ)≤3*L →
      ∃ (r : ℕ) (T : Finset (Poly K 3)), 0<r ∧
        (T.card:ℝ)*r≤C*δ*B^(2/(δ:ℝ))*L^9 ∧ (∀ H∈T, H.IsHomogeneous r ∧ ¬F∣H) ∧
        ∀ p∈atHeight (hypersurface F) B, ∃ H∈T, p∈hypersurface H := by
  obtain ⟨C,one,all⟩ := smallDegreePlane_coverCostOfSmoothClasses K 2 (by norm_num) (fun _ ↦ Set.univ) (by
    intro A aOne
    obtain ⟨D,dOne,budget⟩ := smoothPlane_hilbertPrimeBudget K aOne
    refine ⟨D,dOne,?_⟩
    intro δ u F B model hom irr dtwo du btwo size P maximal np content prime
    have dp : (0:ℝ)≤δ := Nat.cast_nonneg _
    obtain ⟨cuts,num,proper,cover⟩ := smoothPlane_primeEquations model hom irr dtwo (Nat.le_add_right δ u)
      aOne (by linarith) P maximal np content
      (budget dtwo du btwo (by linarith only [dp,size]) prime)
    exact ⟨cuts,num,proper,fun p hp _ ↦ cover p hp⟩)
  refine ⟨C,one,?_⟩
  intro δ F B hom irr two bTwo L small
  obtain ⟨r,T,pos,cost,forms,cover⟩ := all F B hom irr two bTwo small
  exact ⟨r,T,pos,cost,forms,fun p hp ↦ cover p hp (Set.mem_univ p)⟩

end DimensionGrowth
