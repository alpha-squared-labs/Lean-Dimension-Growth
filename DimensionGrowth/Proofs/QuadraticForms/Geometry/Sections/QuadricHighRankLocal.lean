/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricHighRankOriginal
public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.QuotientFourierRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.QuotientAdmissibleOpen
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannAnnihilator
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence

/-! The high-rank split estimate in original residue coordinates, with
the geometric complement of the descended hyperplane as the admissible
open. A rational surjection includes both a change of adapted frame
and restoration of the vertex. -/

@[expose] public noncomputable section
open MvPolynomial Module Matrix
open scoped Classical
namespace DimensionGrowth

def coordinateHyperplane (k : Type) [Field k] {m : ℕ} (i : Fin m) : Submodule k (Vec k m) :=
  (LinearMap.proj i : Vec k m →ₗ[k] k).ker

private theorem coordinateHyperplane_dim (k : Type) [Field k] {m : ℕ} (i : Fin m) :
    finrank k (coordinateHyperplane k i)+1=m := by
  let f : Vec k m →ₗ[k] k := LinearMap.proj i
  change finrank k f.ker+1=m
  have onto : Function.Surjective f := fun c ↦ ⟨fun _ ↦ c,rfl⟩
  have rank := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_self,finrank_fin_fun] at rank
  omega

theorem coordinateHyperplane_baseSpace (k : Type) [Field k] {m : ℕ} (i : Fin m) :
    baseSpace (coordinateHyperplane k i)=coordinateHyperplane (Alg k) i := by
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    change algebraMap k (Alg k) (x i)=0
    rw [show x i=0 from hx,map_zero]
  · rw [baseSpace_finrank]
    have ground := coordinateHyperplane_dim k i
    have geom := coordinateHyperplane_dim (Alg k) i
    omega

theorem coordinateHyperplane_admissibleOpen (k : Type) [Field k] {m : ℕ} (i : Fin m) :
    admissibleOpen (baseSpace (coordinateHyperplane k i)) {x:Vec (Alg k) m | x i≠0} (m+2) := by
  rw [coordinateHyperplane_baseSpace]
  let H := coordinateHyperplane (Alg k) i
  let U : Chart (Alg k) m := ⟨[],[X i]⟩
  have small : U.bounded 1 := by simp [U,Chart.bounded]
  have eq : {x:Vec (Alg k) m | x i≠0}=U.carrier := by ext x; simp [U,Chart.carrier]
  refine ⟨eq ▸ Chart.complexity_carrier small,[H],by simp [H],by simp,?_,?_,?_⟩
  · intro V member
    obtain rfl : V=H := by simpa using member
    exact coordinateHyperplane_dim (Alg k) i
  · ext x
    simp [H,coordinateHyperplane]
  · intro σ x
    change σ (x i)≠0 ↔ x i≠0
    simp

/-- When the effective quotient has a residue-field adapted model,
this is the conclusion of the local quadric estimate on the original
grid, with its actual section-vertex exclusion and hyperplane mask. -/
theorem quadricHighRank_localRows_pullback (N n : ℕ) (large : 7≤N) :
    ∃ b, ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)], 3<Fintype.card k →
      ∀ (G : Poly k (N+3)), G.IsHomogeneous 3 → effective G=N+3 →
      ∀ (M : Mat k N), M.IsSymm → N+19≤3*M.rank → ∀ (B : Fin N → Poly k 3),
      (∀ i,(B i).IsHomogeneous 2) →
      let e := finrank k (Submodule.span k (Set.range (quadricZeroCentreRestriction B)))
      0<e → (2≤e ∨ Claim.quadraticAndScalarSums) →
      ∀ (C : Vec k 3 → k), (∀ x t,eval (Fin.append x t) G=quadricZeroCentreModel M B C x t) →
      ∀ (L : Vec k n →ₗ[k] Vec k (N+3)), Function.Surjective L →
      let F := linearPullback L G
      let H := (coordinateHyperplane k ((0:Fin 3).natAdd N)).comap L
      let O := {x : Vec (Alg k) n | x ∉ baseSpace H}
      admissibleOpen (baseSpace H) O b ∧ ∀ (ψ : AddChar k ℂ), ψ ≠ 1 → fitsFifth (fun z : Vec k (n+n) ↦
        if geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z) then 0 else
          scalarPiece ψ F {x | geomGrid O x} (fun _ _ a r ↦ a*r*(a+r)≠0) (front z) (back z)) 33 b := by
  classical
  obtain ⟨a,small⟩ := quadricHighRank_original_fitsFifth N large
  obtain ⟨d,lift⟩ := fitsFifth_scalarPiece_surjectivePullback (N+3) n a
  let b := max d (n+((N+3)+2))
  refine ⟨b,?_⟩
  intro k _ _ _ card G cubic full M sym high B hom e rank input C model L onto F H markedOpen
  let i := (0:Fin 3).natAdd N
  let P := (L.toMatrix'.map (algebraMap k (Alg k))).mulVecLin
  let O₀ := {x : Vec (Alg k) (N+3) | x i≠0}
  let O := P ⁻¹' O₀
  let S := {x : Vec k (N+3) | x i≠0}
  let keep := fun (_ _ : Vec k (N+3)) (a r : k) ↦ a*r*(a+r)≠0
  have adm := admissibleOpen_quotientPreimage L (coordinateHyperplane_admissibleOpen k i)
    (geometricQuotient_surjective L onto)
  obtain ⟨complex,V,marked,len,proper,mask,stable⟩ := adm
  have hh : baseSpace H=(baseSpace (coordinateHyperplane k i)).comap P := baseSpace_quotientComap L onto _
  have originalOpen : markedOpen = O := by
    change {x : Vec (Alg k) n | x ∉ baseSpace H} = O
    rw [hh,coordinateHyperplane_baseSpace]
    rfl
  rw [originalOpen]
  refine ⟨⟨complex.enlarge (le_max_right ..),V,hh ▸ marked,len.trans (le_max_right ..),proper,mask,stable⟩,?_⟩
  intro ψ nontriv
  have table := small k card G cubic full M sym high B hom rank input C model ψ nontriv ∅
  have ground := lift k L onto ψ nontriv G S ∅ keep 33 (by norm_num)
    (by simpa only [Set.mem_empty_iff_false,ite_false,S,keep,i,back] using table)
  have maskEq : {x : Vec k n | geomGrid O x}=L ⁻¹' S := by
    ext x
    change (P (extendVec (algebraMap k (Alg k)) x)) i≠0 ↔ L x i≠0
    rw [show P (extendVec (algebraMap k (Alg k)) x)=_ from geometricQuotient_extendVec L x]
    exact (map_ne_zero_iff _ (algebraMap k (Alg k)).injective)
  apply (ground.enlarge (le_max_left ..)).of_norm_le
  intro z
  rw [maskEq]
  simp only [Set.mem_empty_iff_false,ite_false]
  split_ifs
  · exact (norm_zero).le.trans (norm_nonneg _)
  · exact le_rfl

end DimensionGrowth
