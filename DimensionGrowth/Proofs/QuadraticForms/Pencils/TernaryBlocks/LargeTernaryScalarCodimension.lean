/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.TernaryBlocks.LargeTernaryScalarSupport
import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.PlaneSections.TopTwistPolynomialImageGrid
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseHessianRank
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages
import DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.PolynomialFamilyTwists

/-! At fixed original scalars, displacement and tangent frequency, the
last three frequency coordinates are translated by one fixed vector. -/

public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth
variable {k : Type} [Field k] {m : ℕ}

private theorem translatedCodim [IsAlgClosed k] {n j : ℕ} (S : Set (Vec k n)) (v : Vec k n)
    (cod : codimAtLeast S j) : codimAtLeast {x | x+v∈S} j := by
  rcases cod with empty | ⟨cap,dim⟩
  · exact Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun x h ↦ Set.eq_empty_iff_forall_notMem.mp empty (x+v) h)
  let P (i : Fin n) : Poly k (n+0) := X (i.castAdd 0)-C (v i)
  have sub : {x | x+v∈S} ⊆ parametrizedImage S P := by
    intro x hx
    refine ⟨x+v,hx,Fin.elim0,funext fun i ↦ ?_⟩
    simp [P]
  refine Or.inr ⟨cap,(affineDim_mono sub).trans ((parametrizedImage_dimension S P).trans ?_)⟩
  simpa only [Nat.cast_zero,add_zero] using dim

/-- Passing back to the two original scalars loses no codimension on a
fixed scalar slice of the full displacement and frequency space. -/
theorem largeTernary_scalarFibre_codim [IsAlgClosed k] {j b : ℕ} (cap : j≤3)
    (F : Poly k (m+3)) (E : Set (Vec k ((m+3)+3))) (cx : complexity (joint (largeTernary_scalarFibre F E)) b)
    (normal : ∀ (v : Vec k m) (σ a d : k), σ≠0 → codimAtLeast {l | Fin.append (Fin.append v ![σ,a,d]) l∈E} j)
    (a : Vec k 2) : codimAtLeast {z | a∈largeTernary_scalarFibre F E z} j := by
  let n := m+3
  let σ := a 0+a 1
  let r := a 1/σ
  let u := σ*r*(1-r)
  let Z := {z | a∈largeTernary_scalarFibre F E z}
  by_cases nz : σ=0
  · exact Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦ hz.1 nz)
  have head {p s : ℕ} (x : Vec k p) (v : Vec k s) : front (n:=s) (Fin.append x v)=x :=
    funext (Fin.append_left x v)
  have tail {p s : ℕ} (x : Vec k p) (v : Vec k s) : back (m:=p) (Fin.append x v)=v :=
    funext (Fin.append_right x v)
  let J : Fin ((n+n)+2) → Poly k (n+n) := Fin.append X (C ∘ a)
  have same : topTwistChartMap J ⁻¹' joint (largeTernary_scalarFibre F E)=Z := by
    have val (z : Vec k (n+n)) : topTwistChartMap J z=Fin.append z a := by
      funext i; cases i using Fin.addCases <;> simp [topTwistChartMap,J]
    ext z; change topTwistChartMap J z∈joint (largeTernary_scalarFibre F E) ↔ z∈Z
    rw [val]
    change back (m:=n+n) (Fin.append z a)∈largeTernary_scalarFibre F E (front (n:=2) (Fin.append z a)) ↔ a∈largeTernary_scalarFibre F E z
    rw [head,tail]
  have cz : ∃ c,complexity Z c := ⟨_,same ▸ topTwistChart_preimageComplexity J (D:=1) (fun i ↦ by
    cases i using Fin.addCases <;> simp [J]) cx⟩
  obtain ⟨c,cz⟩ := cz
  have fib (h : Vec k n) : dimAtMost {w | Fin.append h w∈Z} (m+(3-j) : ℕ) := by
    apply incidence_dimension_over_head _ (cz.fibre h) Set.univ
      (dimAtMost_of_affineDim_le _ (affineDim_univ m).le) (fun _ _ ↦ Set.mem_univ _)
    intro v
    let g := u • gradientAt F h
    let y := back (m:=m) (n:=3) h 0
    let v' := v+front (n:=3) g
    let S := {l : Vec k 3 | Fin.append (Fin.append v' ![σ,r*y,(r-1)*y]) l∈E}
    have bound := translatedCodim S (back (m:=m) g) (normal v' σ (r*y) ((r-1)*y) nz)
    have small : dimAtMost {l | l+back (m:=m) g∈S} (3-j : ℕ) := by
      rcases bound with empty|⟨_,le⟩
      · exact Or.inl empty
      · exact dimAtMost_of_affineDim_le _ le
    apply dimAtMost_subset _ small
    intro l mem
    have f (p q : ℕ) (x : Vec k (p+q)) (z : Vec k (p+q)) : front (n:=q) (x+z)=front x+front z := rfl
    have b (p q : ℕ) (x : Vec k (p+q)) (z : Vec k (p+q)) : back (m:=p) (x+z)=back x+back z := rfl
    have hit := mem.2
    change largeTernary_pairParameters F _ _ _ _∈E at hit
    change Fin.append (Fin.append v' ![σ,r*y,(r-1)*y]) (l+back (m:=m) g)∈E
    simpa only [largeTernary_pairParameters,head,tail,f,b,v',g,u,r,σ,y] using hit
  have total := incidence_dimension_over_head Z cz Set.univ
    (dimAtMost_of_affineDim_le _ (affineDim_univ n).le) (fun _ _ ↦ Set.mem_univ _) fib
  refine Or.inr ⟨by omega,?_⟩
  have eq : (m+3)+(m+3)-j=n+(m+(3-j)) := by dsimp [n]; omega
  rw [eq]
  exact affineDim_le_of_dimAtMost total

end DimensionGrowth
