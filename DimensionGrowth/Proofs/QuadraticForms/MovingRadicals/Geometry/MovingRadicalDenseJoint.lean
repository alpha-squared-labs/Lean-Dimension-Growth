/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Geometry.MovingRadicalDenseDisplacement
public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Geometry.MovingRadicalDenseFrequency
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseHessianRank
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointGeometry
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.TransverseQuadricIrreducibility

/-! The dense scalar contribution is supported on the intersection
of the lifted displacement quadrics, the linear frequency graph,
and the inverse quadratic in the rank-six complement. -/
public noncomputable section
open Matrix Module MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.MovingRadical
open Pencil
variable {k : Type} [Field k]

@[expose] def denseJoint (F : Poly k 9) (V : Submodule k (Vec k 7)) (A : Mat k 7) (I : Fin 6 ↪ Fin 7)
    (a b : Vec k 7) (s t : Vec k 2) : Set (Vec k 18) :=
  {z | let h := front (m:=9) (n:=9) z
       let w := back (m:=9) (n:=9) z
       eval h (polar F (Fin.append ((-(2:k)⁻¹) • a) s))=0 ∧
       eval h (polar F (Fin.append ((-(2:k)⁻¹) • b) t))=0 ∧
       w∈denseFrequencySpace V a b s t ∧ eval w (denseFrequencyQuadric I (A.submatrix I I))=0}

theorem denseJoint_complexity : ∃ B : ℕ,∀ (k : Type) [Field k] (F : Poly k 9) (V : Submodule k (Vec k 7))
    (A : Mat k 7) (I : Fin 6 ↪ Fin 7) (a b : Vec k 7) (s t : Vec k 2),F.IsHomogeneous 3 →
    complexity (denseJoint F V A I a b s t) B := by
  refine ⟨(18+3+1)+(18+(9+(9+1)+1))+(18+3+1)*(18+(9+(9+1)+1)),?_⟩
  intro k _ F V A I a b s t hom
  let f := rename (Fin.castAdd 9) (polar F (Fin.append ((-(2:k)⁻¹) • a) s))
  let g := rename (Fin.castAdd 9) (polar F (Fin.append ((-(2:k)⁻¹) • b) t))
  let D := rename (Fin.natAdd 9) (denseFrequencyQuadric I (A.submatrix I I))
  let C : Chart k 18 := ⟨[f,g,D],[]⟩
  have df : f.totalDegree≤3 := (totalDegree_rename_le ..).trans ((cubicPolar_homogeneous hom _).totalDegree_le.trans (by decide))
  have dg : g.totalDegree≤3 := (totalDegree_rename_le ..).trans ((cubicPolar_homogeneous hom _).totalDegree_le.trans (by decide))
  have dd : (denseFrequencyQuadric I (A.submatrix I I)).IsHomogeneous 2 :=
    homogeneous_linearPullback (principalRead I) (flagFrameQuadric_homogeneous (A.submatrix I I).adjugate)
  have dD : D.totalDegree≤3 := (totalDegree_rename_le ..).trans (dd.totalDegree_le.trans (by decide))
  have bounded : C.bounded 3 := by
    constructor
    · simp [C]
    · intro P mem
      rcases (by simpa [C] using mem : P=f ∨ P=g ∨ P=D) with rfl|rfl|rfl <;> assumption
  let H : Vec k 18 →ₗ[k] Vec k 9 := LinearMap.funLeft k k (Fin.natAdd 9)
  let W := denseFrequencySpace V a b s t
  have eq : denseJoint F V A I a b s t=C.carrier ∩ H ⁻¹' (W:Set _) := by
    ext z
    change (_ ∧ _ ∧ _ ∧ _) ↔ (z∈C.carrier ∧ H z∈W)
    have chart : z∈C.carrier ↔ eval z f=0 ∧ eval z g=0 ∧ eval z D=0 := by simp [C,Chart.carrier]
    rw [chart]
    simp only [f,g,D,eval_rename]
    exact ⟨fun m ↦ ⟨⟨m.1,m.2.1,m.2.2.2⟩,m.2.2.1⟩,fun m ↦ ⟨m.1.1,m.1.2.1,m.2,m.1.2.2⟩⟩
  rw [eq];exact (Chart.complexity_carrier bounded).inter (complexity_linearPullback H (quadricZeroCentre_linearSpace_complexity W))

theorem denseJoint_codim [IsAlgClosed k] [NeZero (2:k)] [NeZero (3:k)] (P : Pencil k 7) {F : Poly k 9} (hom : F.IsHomogeneous 3)
    (full : effective F=9) (floor : P.minRank 3)
    (model : ∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C)
    (V : Submodule k (Vec k 7)) (dim : finrank k V≤5) (I : Fin 6 ↪ Fin 7) (s t : Vec k 2)
    (rk : (P.matrix s).rank=6) (nd : ((P.matrix s).submatrix I I).det≠0)
    (sub : V≤(P.matrix s).mulVecLin.range) (apart : s 0*t 1-s 1*t 0≠0) (a b : Vec k 7) :
    codimAtLeast (denseJoint F V (P.matrix s) I a b s t) 7 := by
  let S := denseJoint F V (P.matrix s) I a b s t
  let X := {h : Vec k 9 | eval h (polar F (Fin.append ((-(2:k)⁻¹) • a) s))=0 ∧ eval h (polar F (Fin.append ((-(2:k)⁻¹) • b) t))=0}
  let Y := {w : Vec k 9 | w∈denseFrequencySpace V a b s t ∧ eval w (denseFrequencyQuadric I ((P.matrix s).submatrix I I))=0}
  obtain ⟨B,sz⟩ := denseJoint_complexity
  have dx : dimAtMost X 7 := denseDisplacement_dimension P hom full floor model s t apart _ _
  have dy : dimAtMost Y 4 := denseFrequency_dimension V dim _ ((P.sym₀.smul _).add (P.sym₁.smul _)) rk I nd sub s t apart a b
  have both := incidence_dimension_over_head (m:=9) (n:=9) (a:=7) (d:=4) S (sz k F V _ I a b s t hom) X dx (fun _ hz ↦ ⟨hz.1,hz.2.1⟩) (fun h ↦
    dimAtMost_subset (T:=Y) (fun w hw ↦ by
      have tail : back (m:=9) (n:=9) (Fin.append h w)=w := funext (Fin.append_right h w)
      exact tail ▸ hw.2.2) dy)
  exact Or.inr ⟨by decide,affineDim_le_of_dimAtMost both⟩

end DimensionGrowth.MovingRadical
