// Compute a minimum of signed integer dot products.
#include <cstdint>
#include <limits>
#include <algorithm>
extern "C" std::int64_t min_dot(int r,int s,int d,const std::int32_t* x,const std::int32_t* y) {
    std::int64_t out=std::numeric_limits<std::int64_t>::max();
    for (int i=0;i<r;i++) {
        const std::int32_t* a=x+i*d;
        for (int j=0;j<s;j++) {
            const std::int32_t* b=y+j*d;
            std::int64_t v=0;
            for(int k=0;k<d;k++)
                v+=static_cast<std::int64_t>(a[k])*b[k];
            out=std::min(v,out);
        }
    }
    return out;
}
