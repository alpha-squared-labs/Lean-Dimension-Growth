/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagHeightIncidence
public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.ContainedSpacePluckerIncidence
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.NormalFlagQuadricComponent
public import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.CubicSingularComponentBound
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagHeightModels

/-! A Grassmann pivot makes the basis matrix of a maximal singular
quadric span unique. The normal and transverse tensor may vary in
positive-dimensional fibres of the same integer incidence. -/

@[expose] public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth.LargeTernaryPlucker
variable {n r : ℕ}

def pivot {k : Type} [CommRing k] (p : Fin r → Fin n) (M : Matrix (Fin n) (Fin r) k) : Prop :=
  ∀ i j,M (p i) j=(1 : Mat k r) i j

private theorem pivot_unique {k : Type} [Field k] {p : Fin r → Fin n} {M N : Matrix (Fin n) (Fin r) k}
    (hm : pivot p M) (hn : pivot p N) (same : M.mulVecLin.range=N.mulVecLin.range) : M=N := by
  have read (A : Matrix (Fin n) (Fin r) k) (h : pivot p A) (x : Vec k r) (i : Fin r) :
      (A *ᵥ x) (p i)=x i := by
    calc _ = ((1 : Mat k r) *ᵥ x) i := by
              change (∑ j,A (p i) j*x j)=∑ j,(1 : Mat k r) i j*x j
              exact Finset.sum_congr rfl fun j _ ↦ congrArg (·*x j) (h i j)
         _ = _ := congrFun (one_mulVec x) i
  ext i j
  have mem : M *ᵥ Pi.single j 1∈N.mulVecLin.range := same ▸ LinearMap.mem_range_self M.mulVecLin _
  obtain ⟨x,eq⟩ := mem
  have coord : x=Pi.single j 1 := funext fun a ↦
    (read N hn x a).symm.trans ((congrFun eq (p a)).trans (read M hm _ a))
  rw [coord] at eq
  simpa only [mulVecLin_apply,mulVec_single_one,col_apply] using (congrFun eq i).symm

abbrev slots (n r : ℕ) := FlagFrameLength n r+1

def equations (c : FlagRankChart n r) (p h : Fin r → Fin n) :
    List (Poly ℤ (FlagParameters n+slots n r)) :=
  let t : Vec (Poly ℤ (FlagParameters n+slots n r)) (FlagParameters n) := X ∘ Fin.castAdd (slots n r)
  let w : Vec (Poly ℤ (FlagParameters n+slots n r)) (slots n r) := X ∘ Fin.natAdd (FlagParameters n)
  let z := Fin.init w
  let M := flagBasisEntries z
  (w (Fin.last (FlagFrameLength n r))-rowMinor Mᵀ h) ::
    (Finset.univ.toList.map (fun ij : Fin r × Fin r ↦ M (p ij.1) ij.2-(1 : Mat _ r) ij.1 ij.2) ++
    Finset.univ.toList.map (flagTestValue (flagCubicModel t) z c.1))

def inequations (c : FlagRankChart n r) : List (Poly ℤ (FlagParameters n+slots n r)) :=
  [flagRankValue c (Fin.init (X ∘ Fin.natAdd (FlagParameters n)))]

theorem incidence {k : Type} [Field k] (c : FlagRankChart n r) (p h : Fin r → Fin n)
    (t : Vec k (FlagParameters n)) (w : Vec k (FlagFrameLength n r+1)) :
    let z := Fin.init w
    let M := flagBasisEntries z
    w∈incidenceFibre (equations c p h) (inequations c) t ↔
      w (Fin.last (FlagFrameLength n r))=rowMinor Mᵀ h ∧ pivot p M ∧
      flagFrameTests (flagCubicModel t) M (flagQuadricEntries z) (flagNormalEntries z) c.1 ∧ flagRankValue c z≠0 := by
  intro z M
  let φ := eval₂Hom (Int.castRingHom k) (Fin.append t w)
  let T : Vec (Poly ℤ (FlagParameters n+slots n r)) (FlagParameters n) := X ∘ Fin.castAdd (slots n r)
  let W : Vec (Poly ℤ (FlagParameters n+slots n r)) (slots n r) := X ∘ Fin.natAdd (FlagParameters n)
  have tp : φ ∘ T=t := by ext i; simp [φ,T]
  have wp : φ ∘ W=w := by ext i; simp [φ,W]
  have zp : φ ∘ Fin.init W=z := funext fun i ↦ congrFun wp i.castSucc
  have mp : (flagBasisEntries (Fin.init W)).map φ=M := Matrix.ext fun i j ↦ congrFun zp (flagFrameSlot (.inr (.inl (i,j))))
  have one (i j : Fin r) : φ ((1 : Mat _ r) i j)=(1 : Mat k r) i j := by simp [Matrix.one_apply,apply_ite φ]
  change ((∀ f∈equations c p h,φ f=0) ∧ ∀ f∈inequations c,φ f≠0) ↔ _
  simp only [equations,inequations,List.forall_mem_cons,List.forall_mem_append,List.forall_mem_map,Finset.mem_toList,
    Finset.mem_univ,true_implies,List.not_mem_nil,false_implies,implies_true,and_true,Prod.forall]
  change ((φ (W _-rowMinor (flagBasisEntries (Fin.init W))ᵀ h)=0 ∧
    (∀ i j,φ (flagBasisEntries (Fin.init W) (p i) j-(1 : Mat _ r) i j)=0) ∧
    ∀ a,φ (flagTestValue (flagCubicModel T) (Fin.init W) c.1 a)=0) ∧ φ (flagRankValue c (Fin.init W))≠0) ↔ _
  rw [flagRankValue_map,zp]
  simp only [map_sub,←rowMinor_map,show (flagBasisEntries (Fin.init W))ᵀ.map φ=Mᵀ from congrArg Matrix.transpose mp,
    show φ (W (Fin.last (FlagFrameLength n r)))=w _ from congrFun wp _,sub_eq_zero,one,
    flagTestValue_map,flagCubicModel_map,tp,zp,flagTestValue_iff]
  have entry (i j) : φ (flagBasisEntries (Fin.init W) i j)=M i j := congrFun (congrFun mp i) j
  simp only [entry,pivot,and_assoc,M]

theorem finiteMinor {k : Type} [Field k] [CharZero k] [IsAlgClosed k] (dim : r+3=n) {d : ℕ}
    (ambient : d+4=n) (pos : 0<d) (c : FlagRankChart n r) (p h : Fin r → Fin n)
    (t : Vec k (FlagParameters n)) (hom : (flagCubicModel t).IsHomogeneous 3)
    (sing : affineDim (singularCone (flagCubicModel t))=d) :
    ((fun w : Vec k (FlagFrameLength n r+1) ↦ w (Fin.last (FlagFrameLength n r))) ''
      incidenceFibre (equations c p h) (inequations c) t).Finite := by
  let F := flagCubicModel (n:=n) t
  let I := incidenceFibre (equations c p h) (inequations c) t
  let Ms := (fun w ↦ flagBasisEntries (Fin.init w)) '' I
  have fin := (cubic_maxSingularComponents_card hom (by omega) sing pos).1
  have matrices : Ms.Finite := by
    apply Set.Finite.of_injOn (f:=fun M : Matrix (Fin n) (Fin r) k ↦ M.mulVecLin.range)
      (t:=(Submodule.span k) '' {Z | maxSingularComponent F Z}) _ _ (fin.image _)
    · rintro M ⟨w,hw,rfl⟩
      obtain ⟨_,_,tests,nonzero⟩ := (incidence c p h t w).mp hw
      let V := flagBasisEntries (Fin.init w)
      let Q := flagQuadricEntries (Fin.init w)
      have full := (flagFrame_rank_iff_minor V r).mpr ⟨c.2.1.1,c.2.1.2,left_ne_zero_of_mul nonzero⟩
      have rank := (flagFrame_rank_iff_minor (Vᵀ*Q*V) 3).mpr ⟨c.2.2.1,c.2.2.2,right_ne_zero_of_mul nonzero⟩
      obtain ⟨width,flag⟩ := flagFrame_to_normalFlag F hom V Q _ tests full
      obtain ⟨Z,component,span,_⟩ := normalFlag_quadricComponent hom flag rank (by rw [width];exact dim) ambient sing
      exact ⟨Z,component,span⟩
    · rintro M ⟨v,hv,rfl⟩ N ⟨w,hw,rfl⟩ same
      exact pivot_unique ((incidence c p h t v).mp hv).2.1 ((incidence c p h t w).mp hw).2.1 same
  apply (matrices.image (fun M ↦ rowMinor Mᵀ h)).subset
  rintro a ⟨w,hw,rfl⟩
  exact ⟨_,⟨w,hw,rfl⟩,((incidence c p h t w).mp hw).1.symm⟩

end DimensionGrowth.LargeTernaryPlucker
