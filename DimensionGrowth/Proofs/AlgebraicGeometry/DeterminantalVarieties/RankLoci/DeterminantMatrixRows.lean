/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.RankLoci.DeterminantMatrixRowSupports
public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.Equations.DeterminantQuotientRows
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.RankLoci.DeterminantSectionEffective
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations

/-! Local frequency rows for the full determinant in nine effective
variables and their pullback to arbitrary original residue coordinates. -/

public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

theorem determinantMatrix_tableOfBounds {k : Type} [Field k] [Fintype k]
    (V : Vec k (9+9) → ℂ) (C : ℝ) {b : ℕ}
    (P Q S T : Set (Vec (Alg k) (9+9)))
    (cp : complexity P b) (dp : codimAtLeast P 1)
    (cq : complexity Q b) (dq : codimAtLeast Q 3)
    (cs : complexity S b) (ds : codimAtLeast S 7)
    (ct : complexity T b) (dt : codimAtLeast T 13)
    (bound : ∀ (z : Vec k (9+9)) (e : ℕ), 3≤e →
      (extendVec (algebraMap k (Alg k)) z∈P → 4≤e) → (extendVec (algebraMap k (Alg k)) z∈Q → 5≤e) →
      (extendVec (algebraMap k (Alg k)) z∈S → 6≤e) → (extendVec (algebraMap k (Alg k)) z∈T → 7≤e) →
      ‖V z‖≤C*residueSize k^e) :
    rows V determinantMatrixTable (19+b+b+b+b) C := by
  let W (a : ℝ × ℕ) : Set (Vec (Alg k) (9+9)) := match a.2 with
    | 0 => Set.univ
    | 1 => P
    | 3 => Q
    | 7 => S
    | _ => T
  let chart : Chart (Alg k) (9+9) := ⟨[],[]⟩
  have whole : complexity (Set.univ : Set (Vec (Alg k) (9+9))) 19 :=
    ⟨by decide,[chart],by simp,by simp [chart,Chart.bounded],by simp [chart,Chart.carrier]⟩
  refine ⟨W,?_,?_⟩
  · intro a ha
    simp only [determinantMatrixTable,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl
    · exact ⟨whole.enlarge (by omega),Or.inr ⟨by decide,by simpa only [W,Nat.sub_zero] using (affineDim_univ (9+9)).le⟩⟩
    · exact ⟨cp.enlarge (by omega),dp⟩
    · exact ⟨cq.enlarge (by omega),dq⟩
    · exact ⟨cs.enlarge (by omega),ds⟩
    · exact ⟨ct.enlarge (by omega),dt⟩
  intro z
  let w := extendVec (algebraMap k (Alg k)) z
  let tab : List (ℝ × ℕ) := determinantMatrixTable
  have choose (e j : ℕ) (entry : ((e:ℝ),j)∈tab) (on : w∈W (e,j))
      (ord : 3≤e) (p : w∈P → 4≤e) (q : w∈Q → 5≤e) (s : w∈S → 6≤e) (t : w∈T → 7≤e) :
      ∃ a∈tab, w∈W a ∧ ‖V z‖ ≤ C*residueSize k^a.1 :=
    ⟨_,entry,on,by simpa only [Real.rpow_natCast] using bound z e ord p q s t⟩
  by_cases t : w∈T
  · exact choose 7 13 (by norm_num [tab,determinantMatrixTable]) t (by decide) (fun _ ↦ by decide) (fun _ ↦ by decide)
      (fun _ ↦ by decide) (fun _ ↦ le_rfl)
  by_cases s : w∈S
  · exact choose 6 7 (by norm_num [tab,determinantMatrixTable]) s (by decide) (fun _ ↦ by decide) (fun _ ↦ by decide)
      (fun _ ↦ le_rfl) (fun h ↦ (t h).elim)
  by_cases q : w∈Q
  · exact choose 5 3 (by norm_num [tab,determinantMatrixTable]) q (by decide) (fun _ ↦ by decide) (fun _ ↦ le_rfl)
      (fun h ↦ (s h).elim) (fun h ↦ (t h).elim)
  by_cases p : w∈P
  · exact choose 4 1 (by norm_num [tab,determinantMatrixTable]) p (by decide) (fun _ ↦ le_rfl) (fun h ↦ (q h).elim)
      (fun h ↦ (s h).elim) (fun h ↦ (t h).elim)
  exact choose 3 0 (by norm_num [tab,determinantMatrixTable]) (Set.mem_univ _) le_rfl
    (fun h ↦ (p h).elim) (fun h ↦ (q h).elim) (fun h ↦ (s h).elim) (fun h ↦ (t h).elim)

theorem geometricDeterminantMatrix_effective {k : Type} [Field k] (F : Poly k 9)
    (model : determinantModel (geometric F)) : effective F=9 := by
  obtain ⟨U,onto,det⟩ := model
  have image : Set.range U={M | ((0 : Mat (Alg k) 3)*M).trace=0} := by
    rw [Set.range_eq_univ.mpr onto]
    simp
  refine (effective_baseChange (E:=Alg k) F).symm.trans ?_
  change effective (geometric F)=9
  rw [determinantFrame_effective (geometric F) 0 U image det,
    LinearMap.range_eq_top.mpr onto,finrank_top,Module.finrank_matrix]
  simp

/-- All five uniform rows on the effective quotient. The coordinate
statement covers both forms of the determinant produced by descent. -/
theorem determinantMatrix_effectiveRows (descent : Claim.formsOfDeterminant) (estimate : Claim.matrixCorrelation) :
    ∃ C ≥ (0:ℝ), ∃ b p₀ : ℕ, ∀ (k : Type) [Field k] [Fintype k], p₀<ringChar k →
      ∀ (F : Poly k 9) (ψ : AddChar k ℂ), F.IsHomogeneous 3 → ψ≠1 → determinantModel (geometric F) →
        rows (fun z : Vec k (9+9) ↦ if front z=0 then 0 else correlationFT ψ (centered F Set.univ) (front z) (back z))
          determinantMatrixTable b C := by
  obtain ⟨p,forms⟩ := descent
  obtain ⟨C,q,sum⟩ := estimate
  obtain ⟨b,supports⟩ := determinantMatrix_originalSupports
  let M := max 0 C
  have pos : 0≤M := le_max_left ..
  refine ⟨M*5,mul_nonneg pos (by norm_num),19+b+b+b+b,max (max p q) 3,?_⟩
  intro k _ _ large F ψ hom nontriv det
  have high := (le_max_left _ _).trans_lt large
  obtain ⟨E,field,finite,algebra,degree,U,N,rank,model⟩ :=
    forms k ((le_max_left ..).trans_lt high) 9 0 F (geometricDeterminantMatrix_effective F det) hom (Or.inl ⟨rfl,det⟩)
  let : Field E := field
  let : Fintype E := finite
  let : Algebra k E := algebra
  have zero : N=0 := (determinantFrame_rankLtOne _).mp (by omega)
  subst N
  have char : 3<ringChar E := ((le_max_right ..).trans_lt large).trans_eq (Algebra.ringChar_eq k E)
  have small (n : ℕ) (n₀ : 0<n) (n₃ : n≤3) : (n:E)≠0 := fun eq ↦
    (n₃.trans_lt char).not_ge (Nat.le_of_dvd n₀ ((ringChar.spec E n).mp eq))
  let : NeZero (2:E) := ⟨by simpa using small 2 (by decide) (by decide)⟩
  let : NeZero (3:E) := ⟨by simpa using small 3 (by decide) (by decide)⟩
  obtain ⟨P,Q,S,T,cP,dP,cQ,dQ,cS,dS,cT,dT,points⟩ := supports k E F U model degree
  apply determinantMatrix_tableOfBounds _ _ P Q S T cP dP cQ dQ cS dS cT dT
  intro z e three p₄ p₅ p₆ p₇
  let r := residueSize k
  have unit : 1≤r := Nat.one_le_cast.mpr Fintype.card_pos
  have positive : 0≤r := zero_le_one.trans unit
  by_cases zero : front z=(0 : Vec k 9)
  · simp only [zero,ite_true,norm_zero]
    exact mul_nonneg (mul_nonneg pos (by norm_num)) (pow_nonneg positive _)
  simp only [zero,ite_false]
  obtain ⟨A,real,trace⟩ := matrixPresentation_dualTrace F U model degree (back z)
  have bound := sum k E ((le_max_right ..).trans_lt high) degree F U model ψ (front z) (back z) A nontriv zero real trace
  let term (i : ℕ) : ℝ := if detExceptional i (U (front z)) A then r^i else 0
  obtain ⟨four,five,six,seven⟩ := points z A zero trace
  have scaled (i : ℕ) (order : detExceptional i (U (front z)) A → i≤e) : term i≤r^e := by
    by_cases hit : detExceptional i (U (front z)) A
    · simpa only [term,hit,ite_true] using pow_le_pow_right₀ unit (order hit)
    · simpa only [term,hit,ite_false] using pow_nonneg positive e
  have each (i : ℕ) : 0≤term i := by dsimp [term]; split_ifs <;> positivity
  have expanded : (∑ i ∈ Finset.Icc 4 7, term i)=term 4+term 5+term 6+term 7 := by
    rw [show Finset.Icc 4 7=({4,5,6,7}:Finset ℕ) by decide]
    simp [add_assoc]
  have numerical : r^3+(term 4+term 5+term 6+term 7)≤5*r^e := by
    have max₄ := scaled 4 (fun h ↦ p₄ (four h))
    have max₅ := scaled 5 (fun h ↦ p₅ (five h))
    have max₆ := scaled 6 (fun h ↦ p₆ (six h))
    have max₇ := scaled 7 (fun h ↦ p₇ (seven h))
    linarith [pow_le_pow_right₀ unit three]
  change ‖_‖≤C*(r^3+∑ i ∈ Finset.Icc 4 7, term i) at bound
  rw [expanded] at bound
  apply bound.trans
  calc
    _ ≤ M*(r^3+(term 4+term 5+term 6+term 7)) := mul_le_mul_of_nonneg_right (le_max_right ..)
      (add_nonneg (pow_nonneg positive _) (add_nonneg (add_nonneg (add_nonneg (each 4) (each 5)) (each 6)) (each 7)))
    _ ≤ M*(5*r^e) := mul_le_mul_of_nonneg_left numerical pos
    _ = _ := (mul_assoc ..).symm

/-- Full determinant rows after restoring an arbitrary vector vertex. -/
theorem determinantMatrix_originalRows (descent : Claim.formsOfDeterminant) (estimate : Claim.matrixCorrelation) (n : ℕ) :
    ∃ C ≥ (0:ℝ), ∃ b p₀ : ℕ, ∀ (k : Type) [Field k] [Fintype k], p₀<ringChar k →
      ∀ (L : Vec k n →ₗ[k] Vec k 9), Function.Surjective L → ∀ (G : Poly k 9) (ψ : AddChar k ℂ),
        G.IsHomogeneous 3 → ψ≠1 → determinantModel (geometric G) →
        rows (fun z : Vec k (n+n) ↦ if L (front z)=0 then 0 else
          correlationFT ψ (centered (linearPullback L G) Set.univ) (front z) (back z))
          (quotientFrequencyTable (n-9) determinantMatrixTable) b C := by
  obtain ⟨C,nonneg,b,p,rows⟩ := determinantMatrix_effectiveRows descent estimate
  obtain ⟨b',lift⟩ := centeredCorrelation_quotientRows 9 n b
  exact ⟨C,nonneg,b',p,fun k _ _ high L onto G ψ hom nt det ↦
    lift k L onto G ψ nt C _ nonneg (rows k high G ψ hom nt det)⟩

end DimensionGrowth
