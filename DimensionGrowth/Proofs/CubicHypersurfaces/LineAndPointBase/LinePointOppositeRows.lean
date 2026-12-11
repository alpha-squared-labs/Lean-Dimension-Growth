/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.LineAndPointBase.LinePointHessianDisplacements
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLineOriginalOpposite
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.GenericallyFiniteNormalVertex
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeNormalResidueQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseSixPrimeBox
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricOppositeBounds
import all DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLineOriginalOpposite

/-! The opposite-scalar table of the count with a base line and isolated points on the effective quotient
and in the original displacement and frequency variables, for arbitrary
vertices, residual cubics, and geometric presentations with small nonzero fibres. -/
public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.LinePoint
variable {k : Type} [Field k] [IsAlgClosed k] [NeZero (2:k)] {f n : ℕ}

theorem displacementCosts (M : NormalForms k 4 f) (many : 4≤f)
    (shape : lineAndPoints M.base) (gen : M.genericallyFinite) (small : ∀ y≠0,affineDim (M.fiber y)≤1)
    (F : Poly k n) (hom : F.IsHomogeneous 3) (e : Vec k n ≃ₗ[k] (Vec k f × Vec k 4))
    (form : ∀ h,eval h F=dot (e h).1 (M.mapValue (e h).2)+eval (e h).2 M.residual) (r : ℕ) :
    codimAtLeast {h | h∉(⊥ : Submodule k (Vec k n)) ∧ (hessian F h).rank=r} (singleLineOppositeCost r) := by
  by_cases lo : r≤2
  · refine codim_subset ?_ (lowHessian M many shape gen small F hom e form) ?_
    · exact fun h hh ↦ (show (hessian F h).rank=r from hh.2).trans_le lo
    · interval_cases r <;> decide
  by_cases med : r≤4
  · refine codim_subset ?_ (mediumHessian M shape gen small F hom e form) ?_
    · exact fun h hh ↦ (show (hessian F h).rank=r from hh.2).trans_le med
    · have lower : 3≤r := by omega
      interval_cases r <;> decide
  have cost : singleLineOppositeCost r=0 := by unfold singleLineOppositeCost; split <;> (try split) <;> omega
  rw [cost]
  exact Or.inr ⟨Nat.zero_le _,by simpa using (affineDim_mono (Set.subset_univ _)).trans_eq (affineDim_univ n)⟩

/-- The same row table works for all geometric line-plus-points presentations
and all nontrivial additive characters on the actual field of summation.
The original residual cubic is unrestricted. -/
theorem oppositeFixedRows (gauss : Claim.quadraticAndScalarSums) (f : ℕ) (many : 4≤f) :
    let n := f+4
    ∃ b : ℕ,(oppositeRankTable n singleLineOppositeCost).length≤b ∧
      ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)] (F : Poly k n)
        (ψ : AddChar k ℂ), F.IsHomogeneous 3 →
        geomNormal F 4 f (fun M ↦ lineAndPoints M.base ∧ M.genericallyFinite ∧ ∀ y≠0,affineDim (M.fiber y)≤1) →
        ψ≠1 → ringChar k≠2 → rows (fun z : Vec k (n+n) ↦ if front z=0 then 0 else
          scalarPiece ψ F Set.univ (fun _ _ a r ↦ r≠0 ∧ a= -r) (front z) (back z))
          (oppositeRankTable n singleLineOppositeCost) b 2 := by
  intro n
  have cap (m : ℕ) (_ : m≤n) : singleLineOppositeCost m≤n := by
    dsimp [singleLineOppositeCost,n]
    split <;> (try split) <;> omega
  obtain ⟨b,len,rows⟩ := oppositeCubic_rankRows gauss n _ cap
  refine ⟨b,len,?_⟩
  intro k _ _ _ _ F ψ hom ⟨M,model,line,gen,small⟩ nt odd
  let K := Alg k
  let φ := algebraMap k K
  let : NeZero (2:K) := ⟨by simpa only [map_ofNat] using (map_ne_zero φ).mpr (NeZero.ne (2:k))⟩
  have geo := hom.map φ
  have eff := (effective_baseChange (E:=K) F).symm.trans (M.genericallyFinite_effective model gen geo)
  obtain ⟨L,sur,formula⟩ := model
  have same : finrank K (Vec K n)=finrank K (Vec K f × Vec K 4) := by simp [n,finrank_prod]
  let e := LinearEquiv.ofBijective L ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank same).mpr sur,sur⟩
  have origin (h : Vec k n) : geomGrid (⊥ : Submodule K (Vec K n)) h ↔ h=0 := by
    change extendVec φ h=0 ↔ _
    exact ⟨fun eq ↦ funext fun i ↦ φ.injective ((congrFun eq i).trans φ.map_zero.symm),fun eq ↦ by ext;simp [eq,extendVec]⟩
  simpa only [origin] using rows k F ψ ⊥ hom eff nt odd
    (displacementCosts M many line gen small (geometric F) geo e formula)

/-- Every presented effective quotient has the same fixed table on the
actual original displacements and frequencies. The cut is Lh ≠ 0. -/
theorem quotientOppositeRows (gauss : Claim.quadraticAndScalarSums) (n f : ℕ) (hf : 4≤f) (room : f+4≤n) :
    let s := f+4
    let table := quotientFrequencyTable (n-s) (oppositeRankTable s singleLineOppositeCost)
    ∃ b : ℕ, table.length≤b ∧ (∀ a∈table,6*a.1-a.2≤5*(n:ℝ)-16) ∧
      ∀ (k : Type) [Field k] [Fintype k] (ψ : AddChar k ℂ), 3<ringChar k → ψ≠1 →
      ∀ (G : Poly k s) (F : Poly k n) (L : Vec k n →ₗ[k] Vec k s),
        Function.Surjective L → F=linearPullback L G → G.IsHomogeneous 3 →
        geomNormal G 4 f (fun M ↦ lineAndPoints M.base ∧ M.genericallyFinite ∧ ∀ y≠0,affineDim (M.fiber y)≤1) →
        rows (fun z : Vec k (n+n) ↦ if L (front z)=0 then 0 else
          scalarPiece ψ F Set.univ (fun _ _ a r ↦ r≠0 ∧ a= -r) (front z) (back z)) table b 2 := by
  intro s table
  obtain ⟨b,_,effectiveRows⟩ := oppositeFixedRows gauss f hf
  obtain ⟨d,lift⟩ := scalarPiece_nonzeroQuotientRows s n b
  refine ⟨max d table.length,le_max_right ..,?_,?_⟩
  · intro a mem
    have test := quotientFrequency_fifthExponent room _ (effectiveOppositeBudget f hf) a mem
    linarith
  intro k _ _ ψ char nt G F L onto eq hom model
  have nz (j : ℕ) (lo : 0<j) (hi : j≤3) : (j:k)≠0 := fun zero ↦
    (hi.trans_lt char).not_ge (Nat.le_of_dvd lo ((ringChar.spec k j).mp zero))
  let : NeZero (2:k) := ⟨by simpa using nz 2 (by decide) (by decide)⟩
  let : NeZero (3:k) := ⟨by simpa using nz 3 (by decide) (by decide)⟩
  have base := effectiveRows k G ψ hom model nt (by omega)
  obtain ⟨S,sets,bounds⟩ := lift k L onto ψ nt G Set.univ
    (fun _ _ a r ↦ r≠0 ∧ a= -r) 2 _ (by norm_num) base
  rw [eq]
  refine ⟨S,fun a mem ↦ ⟨(sets a mem).1.enlarge (le_max_left ..),(sets a mem).2⟩,?_⟩
  simpa only [Set.preimage_univ] using bounds

/-- On the original cubic, the omitted shifts are precisely the true
vertex. All other shifts meet the fifth-scale budget. -/
theorem originalOppositeRows (gauss : Claim.quadraticAndScalarSums) (n f : ℕ) (hf : 4≤f) (room : f+4≤n) :
    ∃ b : ℕ, ∀ (k : Type) [Field k] [Fintype k] (F : Poly k n) (ψ : AddChar k ℂ),
      3<ringChar k → geoForm 3 F → ψ≠1 →
      geomNormal F 4 f (fun M ↦ lineAndPoints M.base ∧ M.genericallyFinite ∧ ∀ y≠0,affineDim (M.fiber y)≤1) →
      fitsFifth (fun z : Vec k (n+n) ↦ if front z∈vertex F then 0 else
        scalarPiece ψ F Set.univ (fun _ _ a r ↦ r≠0 ∧ a= -r) (front z) (back z)) 2 b := by
  obtain ⟨b,len,budget,rows⟩ := quotientOppositeRows gauss n f hf room
  refine ⟨b,?_⟩
  intro k _ _ F ψ char geo nt shape
  have odd : (2:k)≠0 := Ring.two_ne_zero (by omega)
  let : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap k (Alg k))).mpr odd⟩
  obtain ⟨eff,G,L,onto,eq,geoG,model⟩ := normalForms_residueQuotient _
    (fun M _ h present hom ↦ M.genericallyFinite_effective present h.2.1 hom) char geo shape
  have ker := surjectiveQuotient_vertex_of_effective L onto G eq eff
  refine ⟨_,len,budget,?_⟩
  simp only [ker,SetLike.mem_coe,LinearMap.mem_ker]
  exact rows k ψ char nt G F L onto eq geoG.1 model

end DimensionGrowth.LinePoint
