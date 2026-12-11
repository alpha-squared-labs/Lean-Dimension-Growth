/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricRegularCentreRadical
public import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricLargeEffectiveLocal
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient

/-! The quadric-span count in effective rank at least ten on a residue-field adapted quadric
frame. The regular and zero centre bounds are combined before pulling back to the original grid. -/

public noncomputable section
open MvPolynomial Matrix Module
open scoped Classical
namespace DimensionGrowth

/-- Full nonopposite scalar sum on the standard hyperplane complement, with
arbitrary excluded displacements and positive binary output rank. -/
theorem quadricRadical_original_fitsFifth (N : ℕ) (large : 7≤N) :
    ∃ b, ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)], 3<Fintype.card k →
      ∀ (F : Poly k (N+3)), F.IsHomogeneous 3 → effective F=N+3 →
      ∀ (M : Mat k N), M.IsSymm → (N+19≤3*M.rank ∨ M.rank<N ∧ N+13≤3*M.rank) → ∀ (B : Fin N → Poly k 3),
      (∀ i,(B i).IsHomogeneous 2) →
      let e := finrank k (Submodule.span k (Set.range (quadricZeroCentreRestriction B)))
      0<e → (2≤e ∨ Claim.quadraticAndScalarSums) →
      ∀ (C : Vec k 3 → k), (∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B C x t) →
      ∀ (ψ : AddChar k ℂ), ψ≠1 → ∀ (E : Set (Vec k (N+3))), fitsFifth (fun z : Vec k ((N+3)+(N+3)) ↦
        if front z∈E then 0 else scalarPiece ψ F {a | (back a:Vec k 3) 0≠0} (fun _ _ b r ↦ b*r*(b+r)≠0)
          (front z) (back z)) 34 b := by
  classical
  obtain ⟨a,zero⟩ := quadricZeroCentre_original_rankInput_rows N large
  let n := N+3
  refine ⟨a+(n+n+1),?_⟩
  intro k _ _ _ card F cubic full M sym high B hom e rank input C model ψ nontriv E
  have odd : ringChar k≠2 := fun eq ↦ NeZero.ne (2:k)
    (by simpa using (ringChar.spec k 2).2 (by rw [eq]))
  let O := {t : Vec k 3 | t 0≠0}
  have first := zero k card F cubic full M sym B hom rank input C model ψ nontriv
  have second : fitsFifth (fun z : Vec k ((N+3)+(N+3)) ↦
      quadricRegularCentreScalarPiece F O ψ (front (front z)) (front (back z)) (back (front z)) (back (back z)))
      2 ((N+3)+(N+3)+1) := by
    obtain high | ⟨sing,threshold⟩ := high
    · exact (quadricRegularCentre_original_fitsFifth F M sym high B C model O ψ nontriv odd).monoConstant (by norm_num)
    · exact quadricRegularCentre_radical_fitsFifth F M sym threshold B hom
        (quadricZeroCentre_tangentEssential_of_effective card F cubic full M sym B C model) sing C model O ψ nontriv odd
  have joined := fitsFifth_add (by norm_num : (0:ℝ)≤32) (by norm_num : (0:ℝ)≤2) first second
  norm_num at joined
  apply joined.of_norm_le
  intro z
  let h : Vec k n := front z
  let w : Vec k n := back z
  let d : Vec k N := front h
  let v : Vec k N := front w
  let p : Vec k 3 := back h
  let l : Vec k 3 := back w
  let A := quadricZeroCentreScalarPieceOn F (fun _ ↦ True) O ψ d v p l
  let R := quadricRegularCentreScalarPiece F O ψ d v p l
  let S := {a : Vec k n | (back a:Vec k 3) 0≠0}
  change ‖if h∈E then 0 else scalarPiece ψ F S (fun _ _ b r ↦ b*r*(b+r)≠0) h w‖≤‖(if p 0=0 then 0 else A)+R‖
  by_cases gone : h∈E
  · simp only [gone,ite_true,norm_zero]
    exact norm_nonneg _
  rw [ite_eq_right gone]
  have part := quadricCentre_original_partition F O ψ d v p l
  rw [show Fin.append d p=h from Fin.append_castAdd_natAdd,show Fin.append v l=w from Fin.append_castAdd_natAdd] at part
  change scalarPiece ψ F S (fun _ _ b r ↦ b*r*(b+r)≠0) h w=A+R at part
  rw [part]
  by_cases hp : p 0=0
  · have empty : A=0 := quadricZeroCentre_standard_noNormalShift F ψ d v p l hp
    rw [ite_eq_left hp,empty]
  · rw [ite_eq_right hp]

/-- The improved rank test on the original grid after any surjective rational linear pullback. -/
theorem quadricRadical_fixed_localRows_pullback (N n : ℕ) (large : 7≤N) :
    ∃ b, ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)], 3<Fintype.card k →
      ∀ (G : Poly k (N+3)), G.IsHomogeneous 3 → effective G=N+3 →
      ∀ (M : Mat k N), M.IsSymm → (N+19≤3*M.rank ∨ M.rank<N ∧ N+13≤3*M.rank) → ∀ (B : Fin N → Poly k 3),
      (∀ i,(B i).IsHomogeneous 2) →
      let e := finrank k (Submodule.span k (Set.range (quadricZeroCentreRestriction B)))
      0<e → (2≤e ∨ Claim.quadraticAndScalarSums) →
      ∀ (C : Vec k 3 → k), (∀ x t,eval (Fin.append x t) G=quadricZeroCentreModel M B C x t) →
      ∀ (L : Vec k n →ₗ[k] Vec k (N+3)), Function.Surjective L →
      let F := linearPullback L G
      let H := (coordinateHyperplane k ((0:Fin 3).natAdd N)).comap L
      let O := {x : Vec (Alg k) n | x ∉ baseSpace H}
      admissibleOpen (baseSpace H) O b ∧ ∀ (ψ : AddChar k ℂ), ψ≠1 → fitsFifth (fun z : Vec k (n+n) ↦
        if geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z) then 0 else
          scalarPiece ψ F {x | geomGrid O x} (fun _ _ a r ↦ a*r*(a+r)≠0) (front z) (back z)) 34 b := by
  classical
  obtain ⟨a,small⟩ := quadricRadical_original_fitsFifth N large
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
  have ground := lift k L onto ψ nontriv G S ∅ keep 34 (by norm_num)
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

theorem quadricRadical_localRows_pullback (N n : ℕ) (large : 7≤N) :
    ∃ b, ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)], 3<Fintype.card k →
      ∀ (G : Poly k (N+3)), G.IsHomogeneous 3 → effective G=N+3 →
      ∀ (M : Mat k N), M.IsSymm → (N+19≤3*M.rank ∨ M.rank<N ∧ N+13≤3*M.rank) → ∀ (B : Fin N → Poly k 3),
      (∀ i,(B i).IsHomogeneous 2) →
      let e := finrank k (Submodule.span k (Set.range (quadricZeroCentreRestriction B)))
      0<e → (2≤e ∨ Claim.quadraticAndScalarSums) →
      ∀ (C : Vec k 3 → k), (∀ x t,eval (Fin.append x t) G=quadricZeroCentreModel M B C x t) →
      ∀ (L : Vec k n →ₗ[k] Vec k (N+3)), Function.Surjective L → ∀ (ψ : AddChar k ℂ), ψ≠1 →
      let F := linearPullback L G
      let H := (coordinateHyperplane k ((0:Fin 3).natAdd N)).comap L
      ∃ O : Set (Vec (Alg k) n), admissibleOpen (baseSpace H) O b ∧ fitsFifth (fun z : Vec k (n+n) ↦
        if geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z) then 0 else
          scalarPiece ψ F {x | geomGrid O x} (fun _ _ a r ↦ a*r*(a+r)≠0) (front z) (back z)) 34 b := by
  obtain ⟨b,row⟩ := quadricRadical_fixed_localRows_pullback N n large
  refine ⟨b,?_⟩
  intro k _ _ _ card G cubic full M sym high B hom e rank input C model L onto ψ nt
  obtain ⟨adm,all⟩ := row k card G cubic full M sym high B hom rank input C model L onto
  exact ⟨_,adm,all ψ nt⟩

/-- With at least 19 effective variables, tangential essentiality supplies the rank test. -/
theorem quadricRadical_largeEffective_fixedRows_pullback (N n : ℕ) (large : 16≤N) :
    ∃ b, ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)], 3<Fintype.card k →
      ∀ (G : Poly k (N+3)), G.IsHomogeneous 3 → effective G=N+3 →
      ∀ (M : Mat k N), M.IsSymm → ∀ (B : Fin N → Poly k 3), (∀ i,(B i).IsHomogeneous 2) →
      let e := finrank k (Submodule.span k (Set.range (quadricZeroCentreRestriction B)))
      0<e → (2≤e ∨ Claim.quadraticAndScalarSums) →
      ∀ (C : Vec k 3 → k), (∀ x t,eval (Fin.append x t) G=quadricZeroCentreModel M B C x t) →
      ∀ (L : Vec k n →ₗ[k] Vec k (N+3)), Function.Surjective L →
      let F := linearPullback L G
      let H := (coordinateHyperplane k ((0:Fin 3).natAdd N)).comap L
      let O := {x : Vec (Alg k) n | x ∉ baseSpace H}
      admissibleOpen (baseSpace H) O b ∧ ∀ (ψ : AddChar k ℂ), ψ≠1 → fitsFifth (fun z : Vec k (n+n) ↦
        if geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z) then 0 else
          scalarPiece ψ F {x | geomGrid O x} (fun _ _ a r ↦ a*r*(a+r)≠0) (front z) (back z)) 34 b := by
  obtain ⟨b,high⟩ := quadricRadical_fixed_localRows_pullback N n (by omega)
  refine ⟨b,?_⟩
  intro k _ _ _ card G cubic full M sym B hom e rank input C model
  have essential := quadricZeroCentre_tangentEssential_of_effective card G cubic full M sym B C model
  have nullity := (quadricCentre_radical_le_six M B hom essential).2
  exact high k card G cubic full M sym (by omega) B hom rank input C model

theorem quadricRadical_largeEffective_localRows_pullback (N n : ℕ) (large : 16≤N) :
    ∃ b, ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)], 3<Fintype.card k →
      ∀ (G : Poly k (N+3)), G.IsHomogeneous 3 → effective G=N+3 →
      ∀ (M : Mat k N), M.IsSymm → ∀ (B : Fin N → Poly k 3), (∀ i,(B i).IsHomogeneous 2) →
      let e := finrank k (Submodule.span k (Set.range (quadricZeroCentreRestriction B)))
      0<e → (2≤e ∨ Claim.quadraticAndScalarSums) →
      ∀ (C : Vec k 3 → k), (∀ x t,eval (Fin.append x t) G=quadricZeroCentreModel M B C x t) →
      ∀ (L : Vec k n →ₗ[k] Vec k (N+3)), Function.Surjective L → ∀ (ψ : AddChar k ℂ), ψ≠1 →
      let F := linearPullback L G
      let H := (coordinateHyperplane k ((0:Fin 3).natAdd N)).comap L
      ∃ O : Set (Vec (Alg k) n), admissibleOpen (baseSpace H) O b ∧ fitsFifth (fun z : Vec k (n+n) ↦
        if geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z) then 0 else
          scalarPiece ψ F {x | geomGrid O x} (fun _ _ a r ↦ a*r*(a+r)≠0) (front z) (back z)) 34 b := by
  obtain ⟨b,row⟩ := quadricRadical_largeEffective_fixedRows_pullback N n large
  refine ⟨b,?_⟩
  intro k _ _ _ card G cubic full M sym B hom e rank input C model L onto ψ nt
  obtain ⟨adm,all⟩ := row k card G cubic full M sym B hom rank input C model L onto
  exact ⟨_,adm,all ψ nt⟩

end DimensionGrowth
