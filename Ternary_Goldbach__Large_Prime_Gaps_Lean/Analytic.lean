import Analytic.Weights.Supply
import Analytic.Reduction
import Analytic.PreSieve
import Analytic.Progressions
import Goldbach.Wheel

namespace Goldbach

theorem thirdScreen : ThirdScreen := third_screen (fun _ h => Analytic.cutoff_bound h)

end Goldbach
