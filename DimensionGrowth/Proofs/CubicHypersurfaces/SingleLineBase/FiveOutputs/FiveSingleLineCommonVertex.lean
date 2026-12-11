/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.QuaternaryModels.QuaternaryMixedImagePlane
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.QuaternaryModels.QuaternaryEndpointModels
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseConjugateDirections
import Mathlib.Algebra.MvPolynomial.Funext

/-! A quaternary quadratic system with a single base line and at
least five independent outputs has a common vertex whenever its map
is not generically finite. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

theorem singleLine_smallImage_commonVertex {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {f : ℕ}
    (M : NormalForms k 4 f) (many : 5≤f) (line : singleLine M.base) (failure : ¬M.genericallyFinite) :
    ∃ v : Vec k 4,v≠0 ∧ ∀ i,v∈vertex (M.outputs i) := by
  obtain ⟨U,dim,zero⟩ := normalForms_singleLine_zeroFiber M line
  have base (x) : M.mapValue x=0 ↔ x∈U := Set.ext_iff.mp zero x
  obtain ⟨D,marked⟩ := quaternaryBaseFrame_marked M U dim (fun x hx ↦ (base x).mpr hx)
  have minors (i j h l) : D.mixedMinor i j h l=0 := by
    apply MvPolynomial.funext
    intro x
    rw [map_zero]
    by_contra nz
    have full := D.rank_of_mixedMinor nz
    obtain ⟨y,hy⟩ := D.centre_mem_columns_of_not_genericallyFinite (by omega) failure x full
    have vu : D.source (x,-y)∈U := (base _).mp (by rw [D.split_columns,map_neg,hy,add_neg_cancel])
    have xz := (marked x (-y)).mp vu
    have cols : D.columns 0=0 := by
      apply LinearMap.ext
      intro u
      change D.mixed (binarySegre 0 u)=0
      rw [show binarySegre (0 : Vec k 2) u=0 from funext fun j ↦ by fin_cases j <;> simp [binarySegre],map_zero]
    rw [xz,cols,LinearMap.range_zero,finrank_bot] at full
    omega
  rcases D.mixedMinor_dichotomy minors with ⟨w,_,fixed⟩|⟨y,ny,ker⟩
  · have cap := quaternaryOutputs_binaryRestriction M U dim w (by
      intro v hv z
      obtain ⟨⟨a,b⟩,rfl⟩ := D.source.surjective v
      obtain ⟨⟨x,y⟩,rfl⟩ := D.source.surjective z
      have az := (marked a b).mp hv
      subst a
      rw [←map_add,show (x,y)+(0,b)=(x,y+b) from Prod.ext (add_zero _) rfl,D.split_columns,
        D.split_columns x y,map_add]
      have cancel (u v w : Vec k f) : u+(v+w)-(u+v)=w := by abel
      rw [cancel]
      exact fixed x b)
    omega
  · exact ⟨D.source (0,y),fun zero ↦ ny (congrArg Prod.snd (D.source.map_eq_zero_iff.mp zero)),D.commonKernel_vertex y ker⟩

end DimensionGrowth
