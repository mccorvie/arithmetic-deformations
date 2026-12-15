module

public import Statements
import Masullo.PartI.Chapter3.PrimeComparison.FactorialReduction

/-!
Solution module proving every target theorem declared in `Challenge.lean`
from the library `Masullo`.
-/

namespace Masullo

public theorem main_target : TargetStatement := by
  intro R _ I γ p hp h
  exact pd_reduction γ p hp h

public theorem adiv_3_2_2 : ADIV_3_2_2_Statement := by
  intro A _ G N h r s hrs hd X f _ C a
  exact Masullo.ADIV.DiagonalChart.uniform_cofinality N h r s hrs hd f C a

public theorem adiv_3_2_4 : ADIV_3_2_4_Statement := by
  intro A _ G X f N _ hc
  exact Masullo.ADIV.deRhamComparison_exists f N hc

public theorem adiv_5_1_2 : ADIV_5_1_2_Statement := by
  intro A _ G N R _ _ X p F D hF hD α hα
  exact Masullo.ADIV.PrimeComparison.p_comparison F D hF hD α hα

end Masullo
